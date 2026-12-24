import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace OddPerfect.Paper.TuranKubiliusFD

/-- Reciprocal prime sum `L_P = ∑_{p ∈ P} 1/p`. -/
def Lsum (P : Finset ℕ) : ℚ :=
  ∑ p ∈ P, (1 : ℚ) / (p : ℚ)

/-- Truncated prime-divisor counter `T_P(n) = #{p ∈ P : p ∣ n}`. -/
def Tcount (P : Finset ℕ) (n : ℕ) : ℚ :=
  ∑ p ∈ P, if p ∣ n then (1 : ℚ) else 0

/-- Exact divisor-restricted weight sum `A_d`. -/
def Ad1 (S : Finset ℕ) (a : ℕ → ℚ) (p : ℕ) : ℚ :=
  ∑ n ∈ S, if p ∣ n then a n else 0

/-- Exact pair-divisor weight sum `A_{pr}` (`p ≠ r`). -/
def Ad2 (S : Finset ℕ) (a : ℕ → ℚ) (p r : ℕ) : ℚ :=
  ∑ n ∈ S, if p ∣ n ∧ r ∣ n then a n else 0

/-- **Exact Second-Moment Turán–Kubilius Identity**:
`∑_{n ∈ S} a(n) (T_P(n) - L_P)^2 = (∑_{n ∈ S} a(n)) * L_P^2 + (1 - 2 L_P) * ∑_{p ∈ P} A_p + ∑_{p ∈ P} ∑_{r ∈ P.erase p} A_{pr}`. -/
theorem turan_kubilius_exact_identity (S P : Finset ℕ) (a : ℕ → ℚ) :
    (∑ n ∈ S, a n * (Tcount P n - Lsum P) ^ 2) =
    (∑ n ∈ S, a n) * (Lsum P) ^ 2 +
    (1 - 2 * Lsum P) * (∑ p ∈ P, Ad1 S a p) +
    ∑ p ∈ P, ∑ r ∈ P.erase p, Ad2 S a p r := by
  -- Expand `(T_P n - L_P)^2 = T_P(n)^2 - 2 * L_P * T_P(n) + L_P^2`:
  have hsq : ∀ n ∈ S, (Tcount P n) ^ 2 =
      Tcount P n + ∑ p ∈ P, ∑ r ∈ P.erase p, (if p ∣ n ∧ r ∣ n then (1 : ℚ) else 0) := by
    intro n _
    unfold Tcount
    rw [sq, Finset.sum_mul]
    have hinner : ∀ p ∈ P,
        (if p ∣ n then (1 : ℚ) else 0) * (∑ r ∈ P, if r ∣ n then (1 : ℚ) else 0) =
        (if p ∣ n then (1 : ℚ) else 0) +
        ∑ r ∈ P.erase p, (if p ∣ n ∧ r ∣ n then (1 : ℚ) else 0) := by
      intro p hp
      rw [Finset.mul_sum, ← Finset.add_sum_erase P _ hp]
      congr 1
      · by_cases hpn : p ∣ n <;> simp [hpn]
      · refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hpn : p ∣ n <;> by_cases hrn : r ∣ n <;> simp [hpn, hrn]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have h1 : (∑ n ∈ S, a n * (Tcount P n - Lsum P) ^ 2) =
      (∑ n ∈ S, a n * (Lsum P) ^ 2) +
      (1 - 2 * Lsum P) * (∑ n ∈ S, a n * Tcount P n) +
      ∑ n ∈ S, a n * (∑ p ∈ P, ∑ r ∈ P.erase p, if p ∣ n ∧ r ∣ n then (1 : ℚ) else 0) := by
    have hpt : ∀ n ∈ S, a n * (Tcount P n - Lsum P) ^ 2 =
        a n * (Lsum P) ^ 2 + (1 - 2 * Lsum P) * (a n * Tcount P n) +
        a n * (∑ p ∈ P, ∑ r ∈ P.erase p, if p ∣ n ∧ r ∣ n then (1 : ℚ) else 0) := by
      intro n hn
      have hs := hsq n hn
      linear_combination a n * hs
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1]
  have hL1 : (∑ n ∈ S, a n * (Lsum P) ^ 2) = (∑ n ∈ S, a n) * (Lsum P) ^ 2 :=
    (Finset.sum_mul _ _ _).symm
  have hL2 : (∑ n ∈ S, a n * Tcount P n) = ∑ p ∈ P, Ad1 S a p := by
    unfold Tcount Ad1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
    by_cases hpn : p ∣ n <;> simp [hpn]
  have hL3 : (∑ n ∈ S, a n * (∑ p ∈ P, ∑ r ∈ P.erase p, if p ∣ n ∧ r ∣ n then (1 : ℚ) else 0)) =
      ∑ p ∈ P, ∑ r ∈ P.erase p, Ad2 S a p r := by
    unfold Ad2
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ => ?_
    by_cases h : p ∣ n ∧ r ∣ n <;> simp [h]
  rw [hL1, hL2, hL3]

theorem turan_kubilius_one_sided_prime_bound (S S₀ P : Finset ℕ) (a : ℕ → ℚ)
    (η₁ : ℕ → ℚ) (η₂ : ℕ → ℕ → ℚ)
    (hsub : S₀ ⊆ S)
    (ha_nn : ∀ n ∈ S, 0 ≤ a n)
    (hcop : ∀ n ∈ S₀, ∀ p ∈ P, ¬ p ∣ n)
    (hP_pos : ∀ p ∈ P, 1 ≤ p)
    (hLP : (1 / 2 : ℚ) ≤ Lsum P)
    (hη1_nn : ∀ p ∈ P, 0 ≤ η₁ p)
    (hAp : ∀ p ∈ P, (∑ n ∈ S, a n) / (p : ℚ) - η₁ p ≤ Ad1 S a p)
    (hApr : ∀ p ∈ P, ∀ r ∈ P.erase p, Ad2 S a p r ≤ (∑ n ∈ S, a n) / ((p : ℚ) * (r : ℚ)) + η₂ p r) :
    (∑ n ∈ S₀, a n) ≤
      (∑ n ∈ S, a n) / Lsum P +
      (2 / Lsum P) * (∑ p ∈ P, η₁ p) +
      (1 / (Lsum P) ^ 2) * (∑ p ∈ P, ∑ r ∈ P.erase p, η₂ p r) := by
  set A₁ := ∑ n ∈ S, a n
  set L := Lsum P
  have hA1_nn : 0 ≤ A₁ := Finset.sum_nonneg ha_nn
  have hL_pos : 0 < L := by linarith
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  -- Step 1: `L^2 * ∑_{n ∈ S₀} a n ≤ ∑_{n ∈ S} a n * (T_P n - L)^2`:
  have hlb : L ^ 2 * (∑ n ∈ S₀, a n) ≤ ∑ n ∈ S, a n * (Tcount P n - L) ^ 2 := by
    have h0 : L ^ 2 * (∑ n ∈ S₀, a n) = ∑ n ∈ S₀, a n * (Tcount P n - L) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hTn : Tcount P n = 0 := by
        unfold Tcount
        refine Finset.sum_eq_zero fun p hp => ?_
        simp [hcop n hn p hp]
      rw [hTn]; ring
    rw [h0]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
      mul_nonneg (ha_nn n hn) (sq_nonneg _)
  -- Step 2: Upper-bound RHS of `turan_kubilius_exact_identity` using one-sided `hAp` & `hApr`:
  have hAp_sum : A₁ * L - ∑ p ∈ P, η₁ p ≤ ∑ p ∈ P, Ad1 S a p := by
    have h1 : ∑ p ∈ P, (A₁ / (p : ℚ) - η₁ p) ≤ ∑ p ∈ P, Ad1 S a p := Finset.sum_le_sum hAp
    have h2 : ∑ p ∈ P, (A₁ / (p : ℚ) - η₁ p) = A₁ * L - ∑ p ∈ P, η₁ p := by
      rw [Finset.sum_sub_distrib]
      congr 1
      dsimp only [L, Lsum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hApr_sum : (∑ p ∈ P, ∑ r ∈ P.erase p, Ad2 S a p r) ≤
      A₁ * (L ^ 2 - ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2) +
      ∑ p ∈ P, ∑ r ∈ P.erase p, η₂ p r := by
    have h1 : (∑ p ∈ P, ∑ r ∈ P.erase p, Ad2 S a p r) ≤
        ∑ p ∈ P, ∑ r ∈ P.erase p, (A₁ / ((p : ℚ) * (r : ℚ)) + η₂ p r) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => hApr p hp r hr
    have h2 : (∑ p ∈ P, ∑ r ∈ P.erase p, (A₁ / ((p : ℚ) * (r : ℚ)) + η₂ p r)) =
        A₁ * (L ^ 2 - ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2) +
        ∑ p ∈ P, ∑ r ∈ P.erase p, η₂ p r := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      have hL2 : L ^ 2 = (∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2) +
          ∑ p ∈ P, ∑ r ∈ P.erase p, (1 : ℚ) / ((p : ℚ) * (r : ℚ)) := by
        dsimp only [L, Lsum]
        rw [sq, Finset.sum_mul]
        have hi : ∀ p ∈ P, ((1 : ℚ) / (p : ℚ)) * (∑ r ∈ P, (1 : ℚ) / (r : ℚ)) =
            (1 : ℚ) / (p : ℚ) ^ 2 + ∑ r ∈ P.erase p, (1 : ℚ) / ((p : ℚ) * (r : ℚ)) := by
          intro p hp
          rw [Finset.mul_sum, ← Finset.add_sum_erase P _ hp]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun r _ => by ring
        rw [Finset.sum_congr rfl hi, Finset.sum_add_distrib]
      have hdiff : L ^ 2 - ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2 =
          ∑ p ∈ P, ∑ r ∈ P.erase p, (1 : ℚ) / ((p : ℚ) * (r : ℚ)) := by linarith
      rw [hdiff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  -- Step 3: Combine via `1 - 2 * L ≤ 0` and drop `-A₁ * ∑ 1/p^2 ≤ 0` and `-∑ η₁ ≤ 0`:
  have h1m2L : 1 - 2 * L ≤ 0 := by linarith
  have hmid : (1 - 2 * L) * (∑ p ∈ P, Ad1 S a p) ≤ (1 - 2 * L) * (A₁ * L - ∑ p ∈ P, η₁ p) :=
    mul_le_mul_of_nonpos_left hAp_sum h1m2L
  have hsq_nn : 0 ≤ ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2 :=
    Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (sq_nonneg _)
  have hη1_sum_nn : 0 ≤ ∑ p ∈ P, η₁ p := Finset.sum_nonneg hη1_nn
  have htot : L ^ 2 * (∑ n ∈ S₀, a n) ≤
      A₁ * L + 2 * L * (∑ p ∈ P, η₁ p) + ∑ p ∈ P, ∑ r ∈ P.erase p, η₂ p r := by
    have hid := turan_kubilius_exact_identity S P a
    have hA1sq_nn : 0 ≤ A₁ * ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2 := mul_nonneg hA1_nn hsq_nn
    nlinarith
  -- Divide by `L^2 > 0`:
  have hdiv := div_le_div_of_nonneg_right htot (le_of_lt hL2_pos)
  have hlhs : L ^ 2 * (∑ n ∈ S₀, a n) / L ^ 2 = ∑ n ∈ S₀, a n := by field_simp
  have hrhs : (A₁ * L + 2 * L * (∑ p ∈ P, η₁ p) + ∑ p ∈ P, ∑ r ∈ P.erase p, η₂ p r) / L ^ 2 =
      A₁ / L + (2 / L) * (∑ p ∈ P, η₁ p) + (1 / L ^ 2) * (∑ p ∈ P, ∑ r ∈ P.erase p, η₂ p r) := by
    field_simp
  linarith

end OddPerfect.Paper.TuranKubiliusFD
