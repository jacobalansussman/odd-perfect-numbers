import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace OddPerfect.Paper.Wall3UniversalR1

/-- **Theorem `B-3SHELL-UNIVERSAL-FLUX` (Exact 3-Shell Flux Identity)**:
On ANY connected subgraph `S = A ∪ B ∪ C` (`|A| = a, |B| = b, |C| = c`) with `e_up1` upward edges
`B → A`, `e_hor` horizontal edges in `B`, `e_up2` upward edges `C → B`, and cycle rank `γ`
(`e_up1 + e_hor + e_up2 = (a + b + c - 1) + γ`), BOTH `e * b` and `e * a` cancel identically:
`F(S)/H = (e_up1 - a) + (e - s) * c - e + e * γ`! -/
theorem three_shell_universal_flux_identity (e s a b c e_up1 e_hor e_up2 γ : ℚ)
    (heuler : e_up1 + e_hor + e_up2 = a + b + c - 1 + γ) :
    (e + 1) * e_up1 + e * (e_hor + e_up2) - ((e + 1) * a + e * b + s * c) =
    (e_up1 - a) + (e - s) * c - e + e * γ := by
  have hsub : e_hor + e_up2 = a + b + c - 1 + γ - e_up1 := by linarith
  rw [hsub]
  ring

/-- **Internal-Cycle-Free Global Flux Lower Bound (`#218 B-MODEL3B-R1-COMPLETE-CLOSURE`)**:
Given finite component index set `I` with `a i ≥ 1`, `c i ≥ 0`, `γ i ≥ 0`, `e ≥ 2`, `k_min ≥ 1`,
`e - s ≥ 1 / k_min`, and internal-cycle-free conservation
`∑ i ∈ I, (a i - 1 + c i + γ i) ≥ (k_min * e - 1) * ∑ i ∈ I, a i`:
the internal-cycle-free component flux `F_up i := -1 + (e - 1) * (a i - 1) + (e - s) * c i + e * γ i`
satisfies:
`∑ i ∈ I, F_up i ≥ (e - 1 - 1 / k_min) * (∑ i ∈ I, a i)`! -/
theorem r1_global_flux_lower_bound {ι : Type*} (I : Finset ι)
    (a c γ : ι → ℚ) (e s k_min : ℚ)
    (he : 2 ≤ e) (hk : 1 ≤ k_min) (hgap : 1 / k_min ≤ e - s)
    (ha : ∀ i ∈ I, 1 ≤ a i) (hc : ∀ i ∈ I, 0 ≤ c i) (hγ : ∀ i ∈ I, 0 ≤ γ i)
    (hcons : (k_min * e - 1) * (∑ i ∈ I, a i) ≤ ∑ i ∈ I, (a i - 1 + c i + γ i)) :
    (e - 1 - 1 / k_min) * (∑ i ∈ I, a i) ≤
      ∑ i ∈ I, (-1 + (e - 1) * (a i - 1) + (e - s) * c i + e * γ i) := by
  have hk_pos : 0 < k_min := by linarith
  have hinv_le1 : 1 / k_min ≤ 1 := (div_le_one hk_pos).mpr hk
  have hpt : ∀ i ∈ I, -1 + (1 / k_min) * (a i - 1 + c i + γ i) ≤
      -1 + (e - 1) * (a i - 1) + (e - s) * c i + e * γ i := by
    intro i hi
    have ha1 : 0 ≤ a i - 1 := by have := ha i hi; linarith
    have hc0 : 0 ≤ c i := hc i hi
    have hγ0 : 0 ≤ γ i := hγ i hi
    have h1 : (1 / k_min) * (a i - 1) ≤ (e - 1) * (a i - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) ha1
    have h2 : (1 / k_min) * c i ≤ (e - s) * c i :=
      mul_le_mul_of_nonneg_right hgap hc0
    have h3 : (1 / k_min) * γ i ≤ e * γ i :=
      mul_le_mul_of_nonneg_right (by linarith) hγ0
    linarith
  have hsum1 : ∑ i ∈ I, (-1 + (1 / k_min) * (a i - 1 + c i + γ i)) ≤
      ∑ i ∈ I, (-1 + (e - 1) * (a i - 1) + (e - s) * c i + e * γ i) :=
    Finset.sum_le_sum hpt
  have hM_le_V : (I.card : ℚ) ≤ ∑ i ∈ I, a i := by
    calc (I.card : ℚ) = ∑ _i ∈ I, (1 : ℚ) := by simp [Finset.sum_const]
      _ ≤ ∑ i ∈ I, a i := Finset.sum_le_sum ha
  have hsum_lhs : (∑ i ∈ I, (-1 + (1 / k_min) * (a i - 1 + c i + γ i))) =
      -(I.card : ℚ) + (1 / k_min) * ∑ i ∈ I, (a i - 1 + c i + γ i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const]
  have hcons_scaled : (e - 1 / k_min) * (∑ i ∈ I, a i) ≤
      (1 / k_min) * ∑ i ∈ I, (a i - 1 + c i + γ i) := by
    have h1 := mul_le_mul_of_nonneg_left hcons (le_of_lt (div_pos one_pos hk_pos))
    have hid : (1 / k_min) * ((k_min * e - 1) * ∑ i ∈ I, a i) = (e - 1 / k_min) * ∑ i ∈ I, a i := by
      field_simp
    linarith
  linarith

/-- **Universal `e = 2, k_min = 1, b_2 ≥ 2` Closure (`#219` Polish `B2`)**:
When `e = 2`, `2 - s ≥ 3/2` (`b_2 ≥ 2 ⇒ s ≤ 1/2`), and conservation gives
`∑ (a_i - 1 + c_i + γ_i) ≥ ∑ a_i` (equivalently `∑ c_i + ∑ γ_i ≥ |I|`), we obtain
`∑ F_up i ≥ (1 / 2) * (∑ a_i)` for ALL `(a_i, c_i, γ_i)`! -/
theorem r1_global_flux_e2_b2_ge_2 {ι : Type*} (I : Finset ι)
    (a c γ : ι → ℚ) (s : ℚ)
    (hgap : (3 : ℚ) / 2 ≤ 2 - s)
    (ha : ∀ i ∈ I, 1 ≤ a i) (hc : ∀ i ∈ I, 0 ≤ c i) (hγ : ∀ i ∈ I, 0 ≤ γ i)
    (hcons : (∑ i ∈ I, a i) ≤ ∑ i ∈ I, (a i - 1 + c i + γ i)) :
    (1 / 2 : ℚ) * (∑ i ∈ I, a i) ≤
      ∑ i ∈ I, (-1 + (2 - 1) * (a i - 1) + (2 - s) * c i + 2 * γ i) := by
  have hM_le_V : (I.card : ℚ) ≤ ∑ i ∈ I, a i := by
    calc (I.card : ℚ) = ∑ _i ∈ I, (1 : ℚ) := by simp [Finset.sum_const]
      _ ≤ ∑ i ∈ I, a i := Finset.sum_le_sum ha
  have hCG_ge_M : (I.card : ℚ) ≤ (∑ i ∈ I, c i) + (∑ i ∈ I, γ i) := by
    have hexp : (∑ i ∈ I, (a i - 1 + c i + γ i)) =
        (∑ i ∈ I, a i) - (I.card : ℚ) + (∑ i ∈ I, c i) + (∑ i ∈ I, γ i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hpt : ∀ i ∈ I, -1 + (a i - 1) + (3 / 2) * c i + (3 / 2) * γ i ≤
      -1 + (2 - 1) * (a i - 1) + (2 - s) * c i + 2 * γ i := by
    intro i hi
    have h1 : (3 / 2) * c i ≤ (2 - s) * c i := mul_le_mul_of_nonneg_right hgap (hc i hi)
    have h2 : (3 / 2) * γ i ≤ 2 * γ i := by linarith [hγ i hi]
    linarith
  have hsum1 := Finset.sum_le_sum hpt
  have hsum_lhs : (∑ i ∈ I, (-1 + (a i - 1) + (3 / 2) * c i + (3 / 2) * γ i)) =
      (∑ i ∈ I, a i) - 2 * (I.card : ℚ) + (3 / 2) * ((∑ i ∈ I, c i) + (∑ i ∈ I, γ i)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **Bounded-Density Positive-Flux Component Pigeonhole (`#218 B-MODEL3B-R1-COMPLETE-CLOSURE`)**:
If `∑ F i ≥ α * S_tot`, `∑ b i ≤ C_B * S_tot`, `0 < S_tot`, `0 < α`, `0 < C_B`, `0 < K_ub`, and
`∀ i ∈ I, F i ≤ K_ub * (a i + c i)` and `0 ≤ b i`, then there EXISTS `i* ∈ I` with:
1. `0 < F i*` and `(α / C_B) * b i* ≤ F i*` (strictly positive density-beating flux!), AND
2. `b i* ≤ (C_B * K_ub / α) * (a i* + c i*)` (automatic constant-ratio component density!). -/
theorem r1_bounded_density_component_exists {ι : Type*} (I : Finset ι)
    (F a b c : ι → ℚ) (S_tot α C_B K_ub : ℚ)
    (hS : 0 < S_tot) (hα : 0 < α) (hCB : 0 < C_B) (hK : 0 < K_ub)
    (hb_nn : ∀ i ∈ I, 0 ≤ b i)
    (hF_sum : α * S_tot ≤ ∑ i ∈ I, F i)
    (hb_sum : ∑ i ∈ I, b i ≤ C_B * S_tot)
    (hF_ub : ∀ i ∈ I, F i ≤ K_ub * (a i + c i)) :
    ∃ i ∈ I, 0 < F i ∧ (α / C_B) * b i ≤ F i ∧ b i ≤ (C_B * K_ub / α) * (a i + c i) := by
  -- Strictly scale: `∑ (F i - (α / C_B) * b i) ≥ 0` and we also want `0 < F i`!
  -- Actually take `c_ratio = α / (2 * C_B)`? Wait: if `∑ F i ≥ α * S_tot > 0` and
  -- `∑ b i ≤ C_B * S_tot`, then `∑ (F i - (α / (2 * C_B)) * b i) ≥ (α / 2) * S_tot > 0`,
  -- so there exists `i ∈ I` with `F i > (α / (2 * C_B)) * b i ≥ 0`!
  -- Even better: if `∑ b i < C_B * S_tot` OR if we pick the maximizer of `F i - (α / C_B) * b i`?
  -- Wait: if `F i = (α / C_B) * b i` for all `i` with `b i = 0` on some `i` and `b i > 0` on another,
  -- picking any `i` with `F i > 0` AND `F i ≥ (α / C_B) * b i` works directly!
  -- Proof by contradiction: suppose for every `i ∈ I`, `F i ≤ 0 ∨ F i < (α / C_B) * b i`:
  have hex : ∃ i ∈ I, 0 < F i ∧ (α / C_B) * b i ≤ F i := by
    by_contra hnone
    push Not at hnone
    -- Partition `I` into `I_pos = {i ∈ I | 0 < F i}` and `I_nonpos = {i ∈ I | F i ≤ 0}`:
    have hpt : ∀ i ∈ I, F i ≤ (α / C_B) * b i := by
      intro i hi
      by_cases hpos : 0 < F i
      · exact le_of_lt (hnone i hi hpos)
      · have hbn : 0 ≤ (α / C_B) * b i := mul_nonneg (div_nonneg (le_of_lt hα) (le_of_lt hCB)) (hb_nn i hi)
        linarith
    -- Furthermore, since `∑ F i ≥ α * S_tot > 0`, `I_pos` is nonempty, so AT LEAST ONE `i ∈ I` has
    -- STRICT inequality `F i < (α / C_B) * b i`!
    have hpos_ex : ∃ i ∈ I, 0 < F i := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ i ∈ I, F i ≤ 0 := Finset.sum_nonpos hall
      nlinarith
    obtain ⟨i0, hi0, hFi0⟩ := hpos_ex
    have hstrict : F i0 < (α / C_B) * b i0 := hnone i0 hi0 hFi0
    have hsum_lt : (∑ i ∈ I, F i) < ∑ i ∈ I, (α / C_B) * b i :=
      Finset.sum_lt_sum hpt ⟨i0, hi0, hstrict⟩
    have hsum_rhs : (∑ i ∈ I, (α / C_B) * b i) ≤ α * S_tot := by
      rw [← Finset.mul_sum]
      have h1 : (α / C_B) * (∑ i ∈ I, b i) ≤ (α / C_B) * (C_B * S_tot) :=
        mul_le_mul_of_nonneg_left hb_sum (div_nonneg (le_of_lt hα) (le_of_lt hCB))
      have h2 : (α / C_B) * (C_B * S_tot) = α * S_tot := by field_simp
      linarith
    linarith
  obtain ⟨i, hi, hFpos, hratio⟩ := hex
  refine ⟨i, hi, hFpos, hratio, ?_⟩
  have h1 : (α / C_B) * b i ≤ K_ub * (a i + c i) := le_trans hratio (hF_ub i hi)
  have hαC_pos : 0 < α / C_B := div_pos hα hCB
  have h2 : b i ≤ (C_B / α) * (K_ub * (a i + c i)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hCB hα))
    have hid : (C_B / α) * ((α / C_B) * b i) = b i := by field_simp
    linarith
  have hid2 : (C_B / α) * (K_ub * (a i + c i)) = (C_B * K_ub / α) * (a i + c i) := by ring
  linarith

/-- **Multi-Shell (`r ≥ 2`) Skip-Layer Tree Flux Identity (`#218` §2)**:
For ANY tree `T = A ∪ B_1 ∪ … ∪ B_r` with `|A| = a`, `|B_j| = b_j`, and total edges
`e_tot = a + (∑ b_j) - 1` (all targeting `A` at height `h_T`), `|A|` cancels identically:
`h_T * e_tot - (h_T * a + ∑ b_j * h_j) = ∑ b_j * (h_T - h_j) - h_T`! -/
theorem multi_shell_skip_layer_flux_identity {r : ℕ}
    (a h_T e_tot : ℚ) (b h : Fin r → ℚ)
    (htree : e_tot = a + (∑ j : Fin r, b j) - 1) :
    h_T * e_tot - (h_T * a + ∑ j : Fin r, b j * h j) =
    (∑ j : Fin r, b j * (h_T - h j)) - h_T := by
  rw [htree]
  have hsplit : (∑ j : Fin r, b j * (h_T - h j)) =
      h_T * (∑ j : Fin r, b j) - ∑ j : Fin r, b j * h j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  linarith

/-- **Universal `r = 2` Skip-Layer Drop (`1 - r_skip ≥ 1/7`, STRICT `> 1/7` when `b₁ ≥ 1`)**:
On `{2, 4, 6}` (`A_v ≤ 6`, `b₁, b₂ : ℕ`, `b₂ ≥ 1`), if `b₁ * (1 - ε) + b₂ * r_skip = A_v`
with `0 < ε < 1`, `0 < r_skip < 1 - ε`, and `b₁ + b₂ ≥ A_v + 1`, then:
- `1/7 ≤ 1 - r_skip` ALWAYS (equality possible only at `b₁ = 0, b₂ = 7, A_v = 6`), AND
- `1/7 < 1 - r_skip` STRICTLY whenever `1 ≤ b₁`! -/
theorem r2_skip_layer_drop_ge_one_seventh {A_v b₁ b₂ : ℕ} {ε r_skip : ℚ}
    (hAv_le : A_v ≤ 6) (hb2 : 1 ≤ b₂)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hr_pos : 0 < r_skip) (hr_lt : r_skip < 1 - ε)
    (hsum_ge : A_v + 1 ≤ b₁ + b₂)
    (hbal : (b₁ : ℚ) * (1 - ε) + (b₂ : ℚ) * r_skip = (A_v : ℚ)) :
    (1 : ℚ) / 7 ≤ 1 - r_skip ∧ (1 ≤ b₁ → (1 : ℚ) / 7 < 1 - r_skip) := by
  have hsum_pos : (0 : ℚ) < ((b₁ + b₂ : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b₁ + b₂)
  have hAv_le_q : (A_v : ℚ) ≤ 6 := by exact_mod_cast hAv_le
  have hsum_ge_q : (A_v : ℚ) + 1 ≤ (b₁ : ℚ) + (b₂ : ℚ) := by exact_mod_cast hsum_ge
  have hfrac_le : (A_v : ℚ) / ((b₁ : ℚ) + (b₂ : ℚ)) ≤ 6 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 7)]
    linarith
  have hle_sum : ((b₁ : ℚ) + (b₂ : ℚ)) * r_skip ≤ (A_v : ℚ) := by
    have hb1_nn : (0 : ℚ) ≤ (b₁ : ℚ) := Nat.cast_nonneg b₁
    have h1 : (b₁ : ℚ) * r_skip ≤ (b₁ : ℚ) * (1 - ε) := mul_le_mul_of_nonneg_left (le_of_lt hr_lt) hb1_nn
    linarith
  have hr_le : r_skip ≤ (A_v : ℚ) / ((b₁ : ℚ) + (b₂ : ℚ)) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  refine ⟨by linarith, ?_⟩
  intro hb1_ge
  have hb1_pos : (0 : ℚ) < (b₁ : ℚ) := by exact_mod_cast (by omega : 0 < b₁)
  have h1 : (b₁ : ℚ) * r_skip < (b₁ : ℚ) * (1 - ε) := mul_lt_mul_of_pos_left hr_lt hb1_pos
  have hlt_sum : ((b₁ : ℚ) + (b₂ : ℚ)) * r_skip < (A_v : ℚ) := by linarith
  have hr_lt_frac : r_skip < (A_v : ℚ) / ((b₁ : ℚ) + (b₂ : ℚ)) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  linarith

end OddPerfect.Paper.Wall3UniversalR1
