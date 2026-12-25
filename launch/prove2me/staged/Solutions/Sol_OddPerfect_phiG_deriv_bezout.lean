import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

private lemma phiG_mul_sub_one {R : Type*} [CommRing R] (n : ℕ) (P : R) :
    (P - 1) * (∑ j ∈ Finset.range n, P ^ j) = P ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma phiG_deriv_linear_rel {R : Type*} [CommRing R] (n : ℕ) (P : R) :
    (∑ j ∈ Finset.range n, P ^ j) + (P - 1) * (∑ j ∈ Finset.range n, (j : R) * P ^ (j - 1)) =
      (n : R) * P ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    cases k with
    | zero => simp
    | succ m =>
      have hid : (∑ j ∈ Finset.range (m + 1), P ^ j) + P ^ (m + 1) +
          (P - 1) * ((∑ j ∈ Finset.range (m + 1), (j : R) * P ^ (j - 1)) + ((m + 1 : ℕ) : R) * P ^ m) =
          ((∑ j ∈ Finset.range (m + 1), P ^ j) +
            (P - 1) * (∑ j ∈ Finset.range (m + 1), (j : R) * P ^ (j - 1))) + P ^ (m + 1) +
          (P - 1) * (((m + 1 : ℕ) : R) * P ^ m) := by ring
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hid, ih, pow_succ]
      push_cast
      ring

theorem solution {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (P : R) :
    ((n : R) - ((n - 1 : ℕ) : R) * P) * (∑ j ∈ Finset.range n, P ^ j) +
      (P ^ 2 - P) * (∑ j ∈ Finset.range n, (j : R) * P ^ (j - 1)) = (n : R) := by
  have h1 := phiG_mul_sub_one n P
  have h2 := phiG_deriv_linear_rel n P
  have hPn : P * P ^ (n - 1) = P ^ n := by
    cases n with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ']
  have hcast : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
    cases n with
    | zero => omega
    | succ m => simp
  rw [hcast]
  linear_combination P * h2 - (n : R) * h1 + (n : R) * hPn
