import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; ring

private lemma six_mul_choose_three (n : ℕ) :
    6 * Nat.choose (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h2 : 2 * Nat.choose (n + 3) 2 = (n + 3) * (n + 2) := two_mul_choose_two (n + 1)
    rw [Nat.choose_succ_succ, mul_add, ih,
      show 6 * Nat.choose (n + 3) 2 = 3 * (2 * Nat.choose (n + 3) 2) by ring, h2]
    ring

private lemma twentyfour_mul_choose_four (n : ℕ) :
    24 * Nat.choose (n + 4) 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h3 : 6 * Nat.choose (n + 4) 3 = (n + 4) * (n + 3) * (n + 2) := six_mul_choose_three (n + 1)
    rw [Nat.choose_succ_succ, mul_add, ih,
      show 24 * Nat.choose (n + 4) 3 = 4 * (6 * Nat.choose (n + 4) 3) by ring, h3]
    ring

private def trunc5 {R : Type*} [CommRing R] (a b c x : R) (m : ℕ) : R :=
  a ^ m * (a ^ 4 + ((m + 4 : ℕ) : R) * a ^ 3 * b * x
    + (((Nat.choose (m + 4) 2 : ℕ) : R) * a ^ 2 * b ^ 2 + ((m + 4 : ℕ) : R) * a ^ 3 * c) * x ^ 2
    + (((Nat.choose (m + 4) 3 : ℕ) : R) * a * b ^ 3 + 2 * ((Nat.choose (m + 4) 2 : ℕ) : R) * a ^ 2 * b * c) * x ^ 3
    + (((Nat.choose (m + 4) 4 : ℕ) : R) * b ^ 4 + 3 * ((Nat.choose (m + 4) 3 : ℕ) : R) * a * b ^ 2 * c
        + ((Nat.choose (m + 4) 2 : ℕ) : R) * a ^ 2 * c ^ 2) * x ^ 4)

private lemma trunc5_dvd {R : Type*} [CommRing R] (a b c x : R) (m : ℕ) :
    x ^ 5 ∣ (a + b * x + c * x ^ 2) ^ (m + 4) - trunc5 a b c x m := by
  induction m with
  | zero =>
    have h2 : Nat.choose 4 2 = 6 := by decide
    have h3 : Nat.choose 4 3 = 4 := by decide
    have h4 : Nat.choose 4 4 = 1 := by decide
    refine ⟨c ^ 4 * x ^ 3 + 4 * b * c ^ 3 * x ^ 2 + 6 * b ^ 2 * c ^ 2 * x + 4 * b ^ 3 * c
      + 4 * a * c ^ 3 * x + 12 * a * b * c ^ 2, ?_⟩
    simp only [trunc5, zero_add, h2, h3, h4]; push_cast; ring
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    have hc2 : ((Nat.choose (m + 1 + 4) 2 : ℕ) : R) =
        ((Nat.choose (m + 4) 2 : ℕ) : R) + ((m + 4 : ℕ) : R) := by
      rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → R) (by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm])
    have hc3 : ((Nat.choose (m + 1 + 4) 3 : ℕ) : R) =
        ((Nat.choose (m + 4) 3 : ℕ) : R) + ((Nat.choose (m + 4) 2 : ℕ) : R) := by
      rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → R) (by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.choose_succ_succ, add_comm])
    have hc4 : ((Nat.choose (m + 1 + 4) 4 : ℕ) : R) =
        ((Nat.choose (m + 4) 4 : ℕ) : R) + ((Nat.choose (m + 4) 3 : ℕ) : R) := by
      rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → R) (by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.choose_succ_succ, add_comm])
    refine ⟨(a + b * x + c * x ^ 2) * q + a ^ m * (b ^ 4 * c * x * ((Nat.choose (m + 4) 4 : ℕ) : R)
      + b ^ 5 * ((Nat.choose (m + 4) 4 : ℕ) : R) + 3 * a * b ^ 2 * c ^ 2 * x * ((Nat.choose (m + 4) 3 : ℕ) : R)
      + 4 * a * b ^ 3 * c * ((Nat.choose (m + 4) 3 : ℕ) : R) + a ^ 2 * c ^ 3 * x * ((Nat.choose (m + 4) 2 : ℕ) : R)
      + 3 * a ^ 2 * b * c ^ 2 * ((Nat.choose (m + 4) 2 : ℕ) : R)), ?_⟩
    simp only [trunc5] at hq ⊢; rw [hc2, hc3, hc4, show m + 1 + 4 = (m + 4) + 1 by omega,
      pow_succ (a + b * x + c * x ^ 2), pow_succ a]
    push_cast at hq ⊢; linear_combination (a + b * x + c * x ^ 2) * hq

private lemma pade2_dvd_fifth {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) (x : R) :
    x ^ 5 ∣ ((d + 1 : R) * (d + 2 : R) * x ^ 2 - 6 * d * (d + 1 : R) * x + 6 * (d : R) ^ 2) ^ d -
      (1 - x) ^ 2 * ((d - 1 : R) * (d - 2 : R) * x ^ 2 - 6 * d * (d - 1 : R) * x + 6 * (d : R) ^ 2) ^ d := by
  match d with
  | 0 => omega
  | 1 => refine ⟨0, by push_cast; ring⟩
  | 2 => refine ⟨0, by push_cast; ring⟩
  | 3 => refine ⟨864 - 1296 * x + 448 * x ^ 2 - 8 * x ^ 3, by push_cast; ring⟩
  | m + 4 =>
    set D : R := ((m + 4 : ℕ) : R) with hD_def
    set C2 : R := ((Nat.choose (m + 4) 2 : ℕ) : R) with hC2_def
    set C3 : R := ((Nat.choose (m + 4) 3 : ℕ) : R) with hC3_def
    set C4 : R := ((Nat.choose (m + 4) 4 : ℕ) : R) with hC4_def
    have hP : x ^ 5 ∣ ((D + 1) * (D + 2) * x ^ 2 - 6 * D * (D + 1) * x + 6 * D ^ 2) ^ (m + 4) -
        trunc5 (6 * D ^ 2) (-6 * D * (D + 1)) ((D + 1) * (D + 2)) x m := by
      convert trunc5_dvd (6 * D ^ 2) (-6 * D * (D + 1)) ((D + 1) * (D + 2)) x m using 1; ring
    have hQ : x ^ 5 ∣ ((D - 1) * (D - 2) * x ^ 2 - 6 * D * (D - 1) * x + 6 * D ^ 2) ^ (m + 4) -
        trunc5 (6 * D ^ 2) (-6 * D * (D - 1)) ((D - 1) * (D - 2)) x m := by
      convert trunc5_dvd (6 * D ^ 2) (-6 * D * (D - 1)) ((D - 1) * (D - 2)) x m using 1; ring
    have hC2 : (2 : R) * C2 - D * (D - 1) = 0 := by
      have h : ((2 * Nat.choose (m + 4) 2 : ℕ) : R) = (((m + 4) * (m + 3) : ℕ) : R) :=
        congrArg (Nat.cast : ℕ → R) (two_mul_choose_two (m + 2))
      dsimp only [D, C2]; push_cast at h ⊢; linear_combination h
    have hC3 : (6 : R) * C3 - D * (D - 1) * (D - 2) = 0 := by
      have h : ((6 * Nat.choose (m + 4) 3 : ℕ) : R) = (((m + 4) * (m + 3) * (m + 2) : ℕ) : R) :=
        congrArg (Nat.cast : ℕ → R) (six_mul_choose_three (m + 1))
      dsimp only [D, C3]; push_cast at h ⊢; linear_combination h
    have hC4 : (24 : R) * C4 - D * (D - 1) * (D - 2) * (D - 3) = 0 := by
      have h : ((24 * Nat.choose (m + 4) 4 : ℕ) : R) =
          (((m + 4) * (m + 3) * (m + 2) * (m + 1) : ℕ) : R) :=
        congrArg (Nat.cast : ℕ → R) (twentyfour_mul_choose_four m)
      dsimp only [D, C4]; push_cast at h ⊢; linear_combination h
    have hT : x ^ 5 ∣ trunc5 (6 * D ^ 2) (-6 * D * (D + 1)) ((D + 1) * (D + 2)) x m -
        (1 - x) ^ 2 * trunc5 (6 * D ^ 2) (-6 * D * (D - 1)) ((D - 1) * (D - 2)) x m := by
      refine ⟨(6 * D ^ 2) ^ m * (2592 * D ^ 4 * C4 + 2592 * D ^ 4 * C3 + 288 * D ^ 4 * C2
        - 10368 * D ^ 5 * C4 - 10368 * D ^ 5 * C3 - 1728 * D ^ 5 * C2 + 15552 * D ^ 6 * C4
        + 15552 * D ^ 6 * C3 + 3096 * D ^ 6 * C2 - 10368 * D ^ 7 * C4 - 10368 * D ^ 7 * C3
        - 2160 * D ^ 7 * C2 + 2592 * D ^ 8 * C4 + 2592 * D ^ 8 * C3 + 504 * D ^ 8 * C2
        - 1296 * x * D ^ 4 * C4 - 1296 * x * D ^ 4 * C3 - 144 * x * D ^ 4 * C2
        + 5184 * x * D ^ 5 * C4 + 4536 * x * D ^ 5 * C3 + 432 * x * D ^ 5 * C2
        - 7776 * x * D ^ 6 * C4 - 5832 * x * D ^ 6 * C3 - 468 * x * D ^ 6 * C2
        + 5184 * x * D ^ 7 * C4 + 3240 * x * D ^ 7 * C3 + 216 * x * D ^ 7 * C2
        - 1296 * x * D ^ 8 * C4 - 648 * x * D ^ 8 * C3 - 36 * x * D ^ 8 * C2), ?_⟩
      simp only [trunc5, ← hD_def, ← hC2_def, ← hC3_def, ← hC4_def]
      linear_combination (6 * D ^ 2) ^ m * ((432 * x ^ 4 * D ^ 5 + 432 * x ^ 4 * D ^ 7) * hC4
        + (-432 * x ^ 3 * D ^ 5 - 1296 * x ^ 3 * D ^ 7 + 1944 * x ^ 4 * D ^ 5 - 1296 * x ^ 4 * D ^ 6
            + 2376 * x ^ 4 * D ^ 7 - 432 * x ^ 4 * D ^ 8) * hC3
        + (2592 * x ^ 2 * D ^ 7 - 864 * x ^ 3 * D ^ 5 + 1296 * x ^ 3 * D ^ 6 - 4320 * x ^ 3 * D ^ 7
            + 1296 * x ^ 3 * D ^ 8 + 1296 * x ^ 4 * D ^ 5 - 2808 * x ^ 4 * D ^ 6 + 3240 * x ^ 4 * D ^ 7
            - 1080 * x ^ 4 * D ^ 8) * hC2)
    have hsum := dvd_add (dvd_sub hP (dvd_mul_of_dvd_right hQ ((1 - x) ^ 2))) hT
    convert hsum using 1; dsimp only [D]; push_cast; ring

theorem solution (d : ℕ) (hd : 1 ≤ d) :
    (Polynomial.X : Polynomial ℤ) ^ 5 ∣
      (((d : Polynomial ℤ) + 1) * ((d : Polynomial ℤ) + 2) * Polynomial.X ^ 2
        - 6 * (d : Polynomial ℤ) * ((d : Polynomial ℤ) + 1) * Polynomial.X + 6 * (d : Polynomial ℤ) ^ 2) ^ d -
      (1 - Polynomial.X) ^ 2 * (((d : Polynomial ℤ) - 1) * ((d : Polynomial ℤ) - 2) * Polynomial.X ^ 2
        - 6 * (d : Polynomial ℤ) * ((d : Polynomial ℤ) - 1) * Polynomial.X + 6 * (d : Polynomial ℤ) ^ 2) ^ d :=
  pade2_dvd_fifth d hd Polynomial.X
