import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; ring

private def trunc3 {R : Type*} [CommRing R] (a b x : R) (m : ℕ) : R :=
  a ^ m * (a ^ 2 + ((m + 2 : ℕ) : R) * a * b * x + ((Nat.choose (m + 2) 2 : ℕ) : R) * b ^ 2 * x ^ 2)

private lemma trunc3_dvd {R : Type*} [CommRing R] (a b x : R) (m : ℕ) :
    x ^ 3 ∣ (a + b * x) ^ (m + 2) - trunc3 a b x m := by
  induction m with
  | zero =>
    have h2 : Nat.choose 2 2 = 1 := by decide
    refine ⟨0, ?_⟩
    simp only [trunc3, zero_add, h2]; push_cast; ring
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    have hc2 : ((Nat.choose (m + 1 + 2) 2 : ℕ) : R) =
        ((Nat.choose (m + 2) 2 : ℕ) : R) + ((m + 2 : ℕ) : R) := by
      rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → R) (by
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm])
    refine ⟨(a + b * x) * q + a ^ m * (b ^ 3 * ((Nat.choose (m + 2) 2 : ℕ) : R)), ?_⟩
    simp only [trunc3] at hq ⊢; rw [hc2, show m + 1 + 2 = (m + 2) + 1 by omega,
      pow_succ (a + b * x), pow_succ a]
    push_cast at hq ⊢; linear_combination (a + b * x) * hq

private lemma pade1_dvd_cube {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) (x : R) :
    x ^ 3 ∣ ((d + 2 : R) * x - 2 * d) ^ d - (1 - x) ^ 2 * ((d - 2 : R) * x - 2 * d) ^ d := by
  match d with
  | 0 => omega
  | 1 => refine ⟨1, by push_cast; ring⟩
  | m + 2 =>
    set D : R := ((m + 2 : ℕ) : R) with hD_def
    set C2 : R := ((Nat.choose (m + 2) 2 : ℕ) : R) with hC2_def
    have hP : x ^ 3 ∣ ((D + 2) * x - 2 * D) ^ (m + 2) - trunc3 (-2 * D) (D + 2) x m := by
      convert trunc3_dvd (-2 * D) (D + 2) x m using 1; ring
    have hQ : x ^ 3 ∣ ((D - 2) * x - 2 * D) ^ (m + 2) - trunc3 (-2 * D) (D - 2) x m := by
      convert trunc3_dvd (-2 * D) (D - 2) x m using 1; ring
    have hC2 : (2 : R) * C2 - D * (D - 1) = 0 := by
      have h : ((2 * Nat.choose (m + 2) 2 : ℕ) : R) = (((m + 2) * (m + 1) : ℕ) : R) :=
        congrArg (Nat.cast : ℕ → R) (two_mul_choose_two m)
      dsimp only [D, C2]; push_cast at h ⊢; linear_combination h
    have hT : x ^ 3 ∣ trunc3 (-2 * D) (D + 2) x m - (1 - x) ^ 2 * trunc3 (-2 * D) (D - 2) x m := by
      refine ⟨(-2 * D) ^ m * (8 * C2 - 8 * D * C2 - 4 * D ^ 2 + 2 * D ^ 2 * C2 + 2 * D ^ 3
        - 4 * x * C2 + 4 * x * D * C2 - x * D ^ 2 * C2), ?_⟩
      simp only [trunc3, ← hD_def, ← hC2_def]
      linear_combination (-2 * D) ^ m * (4 * x ^ 2 * D) * hC2
    have hsum := dvd_add (dvd_sub hP (dvd_mul_of_dvd_right hQ ((1 - x) ^ 2))) hT
    convert hsum using 1; dsimp only [D]; push_cast; ring

theorem solution (d : ℕ) (hd : 1 ≤ d) :
    (Polynomial.X : Polynomial ℤ) ^ 3 ∣
      (((d : Polynomial ℤ) + 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d -
      (1 - Polynomial.X) ^ 2 * (((d : Polynomial ℤ) - 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d :=
  pade1_dvd_cube d hd Polynomial.X
