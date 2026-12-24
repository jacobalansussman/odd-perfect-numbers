import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace OddPerfect.Paper.UltrametricRigidity

/-- Exact quadratic-form sum-of-squares expansion for any tree-ultrametric matrix
`M a b = t_min + ∑ S ∈ T, Δ S * (if a ∈ S ∧ b ∈ S then 1 else 0)` on `x ∈ 1^⊥`. -/
theorem ultrametric_quad_form_identity {r : ℕ}
    (T : Finset (Finset (Fin r))) (t_min : ℚ) (Δ : Finset (Fin r) → ℚ)
    (x : Fin r → ℚ) (hx0 : ∑ a : Fin r, x a = 0) :
    (∑ a : Fin r, ∑ b : Fin r,
      x a * (t_min + ∑ S ∈ T, Δ S * (if a ∈ S ∧ b ∈ S then (1 : ℚ) else 0)) * x b) =
    ∑ S ∈ T, Δ S * (∑ a ∈ S, x a) ^ 2 := by
  have hexpand : ∀ a b : Fin r,
      x a * (t_min + ∑ S ∈ T, Δ S * (if a ∈ S ∧ b ∈ S then (1 : ℚ) else 0)) * x b =
      t_min * x a * x b + ∑ S ∈ T, Δ S * (if a ∈ S then x a else 0) * (if b ∈ S then x b else 0) := by
    intro a b
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun S _ => ?_
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        simp only [ha, hb, and_self, and_false, false_and, ↓reduceIte] <;> ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  have ht0 : (∑ a : Fin r, ∑ b : Fin r, t_min * x a * x b) = 0 := by
    have h1 : ∀ a : Fin r, (∑ b : Fin r, t_min * x a * x b) = t_min * x a * ∑ b : Fin r, x b :=
      fun a => (Finset.mul_sum _ _ _).symm
    simp_rw [h1, hx0, mul_zero, Finset.sum_const_zero]
  rw [ht0, zero_add]
  have hswap1 : (∑ a : Fin r, ∑ b : Fin r,
      ∑ S ∈ T, Δ S * (if a ∈ S then x a else 0) * (if b ∈ S then x b else 0)) =
      ∑ S ∈ T, ∑ a : Fin r, ∑ b : Fin r,
        Δ S * (if a ∈ S then x a else 0) * (if b ∈ S then x b else 0) := by
    calc (∑ a : Fin r, ∑ b : Fin r,
            ∑ S ∈ T, Δ S * (if a ∈ S then x a else 0) * (if b ∈ S then x b else 0))
        = ∑ a : Fin r, ∑ S ∈ T, ∑ b : Fin r,
            Δ S * (if a ∈ S then x a else 0) * (if b ∈ S then x b else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ S ∈ T, ∑ a : Fin r, ∑ b : Fin r,
            Δ S * (if a ∈ S then x a else 0) * (if b ∈ S then x b else 0) := Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hinner : ∀ a : Fin r,
      (∑ b : Fin r, Δ S * (if a ∈ S then x a else 0) * (if b ∈ S then x b else 0)) =
      Δ S * (if a ∈ S then x a else 0) * (∑ b ∈ S, x b) := by
    intro a
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    congr 2; ext b; simp
  simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun a : Fin r => a ∈ S) = S := by ext a; simp
  rw [hfilt]
  ring

/-- **Theorem A55.1 (`[unconditional]` — Universal Ultrametric Ratio Rigidity)**:
For ANY tree-ultrametric matrix `M a b = t_min + ∑ S ∈ T, Δ S * (if a ∈ S ∧ b ∈ S then 1 else 0)`
with `Δ S > 0` and `{a} ∈ T` for every disk `a : Fin r`:
if `m, d : Fin r → ℚ` satisfy `∑ a, m a = d_G`, `∑ a, d a = d_1`, and both `M m` and `M d` are
constant vectors (`c_G · 1` and `c_W · 1`), then **`d_G * d a = d_1 * m a` for EVERY disk `a`**! -/
theorem ultrametric_ratio_rigidity {r : ℕ}
    (T : Finset (Finset (Fin r))) (t_min : ℚ) (Δ : Finset (Fin r) → ℚ)
    (hΔ_pos : ∀ S ∈ T, 0 < Δ S)
    (hsingle : ∀ a : Fin r, ({a} : Finset (Fin r)) ∈ T)
    (m d : Fin r → ℚ) (d_G d_1 c_G c_W : ℚ)
    (hm_sum : ∑ a : Fin r, m a = d_G)
    (hd_sum : ∑ a : Fin r, d a = d_1)
    (hMm : ∀ a : Fin r, (∑ b : Fin r,
      (t_min + ∑ S ∈ T, Δ S * (if a ∈ S ∧ b ∈ S then (1 : ℚ) else 0)) * m b) = c_G)
    (hMd : ∀ a : Fin r, (∑ b : Fin r,
      (t_min + ∑ S ∈ T, Δ S * (if a ∈ S ∧ b ∈ S then (1 : ℚ) else 0)) * d b) = c_W) :
    ∀ a : Fin r, d_G * d a = d_1 * m a := by
  let M : Fin r → Fin r → ℚ :=
    fun a b => t_min + ∑ S ∈ T, Δ S * (if a ∈ S ∧ b ∈ S then (1 : ℚ) else 0)
  let x : Fin r → ℚ := fun a => d_G * d a - d_1 * m a
  have hx0 : ∑ a : Fin r, x a = 0 := by
    simp only [x, Finset.sum_sub_distrib, ← Finset.mul_sum, hd_sum, hm_sum]
    ring
  have hMx : ∀ a : Fin r, (∑ b : Fin r, M a b * x b) = d_G * c_W - d_1 * c_G := by
    intro a
    have hsplit : ∀ b : Fin r, M a b * x b = d_G * (M a b * d b) - d_1 * (M a b * m b) := by
      intro b; simp only [x]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hMd a, hMm a]
  have hquad0 : (∑ a : Fin r, ∑ b : Fin r, x a * M a b * x b) = 0 := by
    have h1 : ∀ a : Fin r, (∑ b : Fin r, x a * M a b * x b) = x a * ∑ b : Fin r, M a b * x b := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1, hMx, ← Finset.sum_mul, hx0, zero_mul]
  have hsos : (∑ S ∈ T, Δ S * (∑ a ∈ S, x a) ^ 2) = 0 := by
    rw [← ultrametric_quad_form_identity T t_min Δ x hx0]
    exact hquad0
  have hterm0 : ∀ S ∈ T, Δ S * (∑ a ∈ S, x a) ^ 2 = 0 := by
    have hnn : ∀ S ∈ T, 0 ≤ Δ S * (∑ a ∈ S, x a) ^ 2 :=
      fun S hS => mul_nonneg (le_of_lt (hΔ_pos S hS)) (sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsos
  intro a
  have ha0 := hterm0 {a} (hsingle a)
  simp only [Finset.sum_singleton] at ha0
  have hΔa : Δ {a} ≠ 0 := ne_of_gt (hΔ_pos {a} (hsingle a))
  have hxsq : (x a) ^ 2 = 0 := (mul_eq_zero.mp ha0).resolve_left hΔa
  have hxa : x a = 0 := sq_eq_zero_iff.mp hxsq
  simp only [x] at hxa
  linarith

/-- **Coprime-Half Disk Count Theorem (`r ≤ 2` at EVERY Prime `p`!)**:
If `d_1 = 2 * u`, `d_G = 2 * v` with `Nat.Coprime u v`, `v ≥ 1`, and disk root counts
`m, d : Fin r → ℕ` satisfy `∀ a, 1 ≤ m a`, `∑ a, m a = 2 * v`, and `2 * v * d a = 2 * u * m a`,
then `v ∣ m a` for EVERY disk `a`, `u ∣ d a` for EVERY disk `a`, AND **`r ≤ 2`**!
(Applies simultaneously to `(8, 6)`, `(8, 10)`, `(12, 10)`, `(12, 14)`, and every `gcd(d_1, d_G) = 2`
stratum at EVERY prime `p`!) -/
theorem coprime_half_disk_count_le_two {r u v : ℕ} (hv : 1 ≤ v) (hcop : Nat.Coprime u v)
    (m d : Fin r → ℕ)
    (hm_pos : ∀ a : Fin r, 1 ≤ m a)
    (hm_sum : ∑ a : Fin r, m a = 2 * v)
    (hrigid : ∀ a : Fin r, (2 * v) * d a = (2 * u) * m a) :
    (∀ a : Fin r, v ∣ m a) ∧ (∀ a : Fin r, u ∣ d a) ∧ r ≤ 2 := by
  have hvm : ∀ a : Fin r, v ∣ m a := by
    intro a
    have hmul : v * d a = u * m a := by have := hrigid a; linarith
    have hdvd : v ∣ u * m a := ⟨d a, hmul.symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  have hud : ∀ a : Fin r, u ∣ d a := by
    intro a
    have hmul : v * d a = u * m a := by have := hrigid a; linarith
    have hdvd : u ∣ v * d a := ⟨m a, hmul⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  have hr2 : r ≤ 2 := by
    have hge : ∀ a : Fin r, v ≤ m a := fun a => Nat.le_of_dvd (by have := hm_pos a; omega) (hvm a)
    have hsum_ge : r * v ≤ ∑ a : Fin r, m a := by
      calc r * v
          = ∑ _a : Fin r, v := by simp [Finset.sum_const, Fintype.card_fin]
        _ ≤ ∑ a : Fin r, m a := Finset.sum_le_sum fun a _ => hge a
    rw [hm_sum] at hsum_ge
    nlinarith
  exact ⟨hvm, hud, hr2⟩

/-- **Sextic (`(8, 6)` / `(8, 10)`) & Octic (`(8, 8)`) Immediate Corollaries**:
- `(8, 6)`: `3 ∣ m a`, `4 ∣ d a`, and `r ≤ 2` at EVERY prime `p`!
- `(8, 10)`: `5 ∣ m a`, `4 ∣ d a`, and `r ≤ 2` at EVERY prime `p`!
- `(8, 8)`: `d a = m a` for EVERY disk `a` at EVERY prime `p`! -/
theorem sextic_and_octic_disk_corollaries :
    (∀ {r : ℕ} (m d : Fin r → ℕ),
      (∀ a, 1 ≤ m a) → (∑ a, m a = 6) → (∀ a, 6 * d a = 8 * m a) →
      (∀ a, 3 ∣ m a) ∧ (∀ a, 4 ∣ d a) ∧ r ≤ 2) ∧
    (∀ {r : ℕ} (m d : Fin r → ℕ),
      (∀ a, 1 ≤ m a) → (∑ a, m a = 10) → (∀ a, 10 * d a = 8 * m a) →
      (∀ a, 5 ∣ m a) ∧ (∀ a, 4 ∣ d a) ∧ r ≤ 2) ∧
    (∀ {r : ℕ} (m d : Fin r → ℕ),
      (∀ a, 8 * d a = 8 * m a) → (∀ a, d a = m a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r m d hpos hsum hrig
    exact coprime_half_disk_count_le_two (u := 4) (v := 3) (by omega) (by decide) m d hpos hsum hrig
  · intro r m d hpos hsum hrig
    exact coprime_half_disk_count_le_two (u := 4) (v := 5) (by omega) (by decide) m d hpos hsum hrig
  · intro r m d hrig a
    have := hrig a; omega

end OddPerfect.Paper.UltrametricRigidity
