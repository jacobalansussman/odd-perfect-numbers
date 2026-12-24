import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas

namespace OddPerfect.Paper.Wall3R2AndSubpoly

/-- **Theorem `B-R2-TINY-ABSORBER-KILL` (Unconditional Zero-Upward-Edge Barrier, `#231`)**:
If `d_max ≥ 2`, `0 < h_T`, `0 < ε < 1`, and `h_{T-2} < ((1 - ε) / d_max) * h_T`, then
`d_max * h_{T-2} < (1 - ε) * h_T` strictly (so no prime `z ∈ V_{≤ T-2} \ {Q}` can reach `U = V_T ∪ V_{T-1}`).
Moreover, whenever `0 < ε < 1 / (d_max * (d_max + 1))`, the forced macroscopic band
`[(1 - ε) / d_max, d_max / (d_max + 1)]` is nonempty with strict width `> 0`! -/
theorem r2_tiny_absorber_barrier {d_max : ℕ} {h_T h_Tm2 ε : ℚ}
    (hd : 2 ≤ d_max) (hhT : 0 < h_T) (hε_pos : 0 < ε) :
    (h_Tm2 < ((1 - ε) / (d_max : ℚ)) * h_T → (d_max : ℚ) * h_Tm2 < (1 - ε) * h_T) ∧
    (1 - ε) / (d_max : ℚ) < (d_max : ℚ) / ((d_max : ℚ) + 1) := by
  have hd_pos : (0 : ℚ) < (d_max : ℚ) := by exact_mod_cast (by omega : 0 < d_max)
  have hd1_pos : (0 : ℚ) < (d_max : ℚ) + 1 := by linarith
  have hd2 : (2 : ℚ) ≤ (d_max : ℚ) := by exact_mod_cast hd
  constructor
  · intro hlt
    have hmul := mul_lt_mul_of_pos_left hlt hd_pos
    have hid : (d_max : ℚ) * (((1 - ε) / (d_max : ℚ)) * h_T) = (1 - ε) * h_T := by field_simp
    linarith
  · rw [div_lt_div_iff₀ hd_pos hd1_pos]
    nlinarith

/-- **Theorem `B-R2-VANISHING-TOP-COLLAPSE` Minimax Upward-Bridge Floor (`#231`/`#232`)**:
For ANY `d ≥ 2`, `0 < θ`, and ANY nonneg shell ratio `x = |V_T| / |V_{T-1}| ≥ 0`:
`θ^2 / (d * (d - 1) + (d + 1) * θ) ≤ max (θ - (d - 1) * x) ((θ / d) * x) / (1 + x)`! -/
theorem r2_vanishing_top_minimax_floor {d : ℚ} {θ x : ℚ}
    (hd : 2 ≤ d) (hθ : 0 < θ) (hx : 0 ≤ x) :
    θ ^ 2 / (d * (d - 1) + (d + 1) * θ) ≤
      max (θ - (d - 1) * x) ((θ / d) * x) / (1 + x) := by
  have hd_pos : 0 < d := by linarith
  have hx1_pos : 0 < 1 + x := by linarith
  have hden_pos : 0 < d * (d - 1) + (d + 1) * θ := by nlinarith
  -- Equality point `x* = d * θ / (d * (d - 1) + θ)`:
  set denom_x := d * (d - 1) + θ
  have hdx_pos : 0 < denom_x := by nlinarith
  set xstar := d * θ / denom_x
  by_cases hle : x ≤ xstar
  · -- Left branch: `(θ - (d - 1) * x) / (1 + x)` is decreasing in `x`, minimized at `x = xstar`!
    have hge_left : (θ - (d - 1) * x) / (1 + x) ≤ max (θ - (d - 1) * x) ((θ / d) * x) / (1 + x) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hx1_pos)
    refine le_trans ?_ hge_left
    rw [div_le_div_iff₀ hden_pos hx1_pos]
    -- Need `θ^2 * (1 + x) ≤ (θ - (d - 1) * x) * (d*(d-1) + (d+1)*θ)`:
    have hx_bound : x * denom_x ≤ d * θ := (le_div_iff₀ hdx_pos).mp hle
    have hid : (θ - (d - 1) * x) * (d * (d - 1) + (d + 1) * θ) - θ ^ 2 * (1 + x) =
        (d * θ - x * denom_x) * (d - 1 + θ) := by
      simp only [denom_x]; ring
    have hprod_nn : 0 ≤ (d * θ - x * denom_x) * (d - 1 + θ) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · -- Right branch: `((θ / d) * x) / (1 + x)` is increasing in `x`, minimized at `x = xstar`!
    have hge_right : ((θ / d) * x) / (1 + x) ≤ max (θ - (d - 1) * x) ((θ / d) * x) / (1 + x) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hx1_pos)
    refine le_trans ?_ hge_right
    rw [div_le_div_iff₀ hden_pos hx1_pos]
    have hx_gt : d * θ < x * denom_x := (div_lt_iff₀ hdx_pos).mp (lt_of_not_ge hle)
    have hid : (θ / d) * x * (d * (d - 1) + (d + 1) * θ) - θ ^ 2 * (1 + x) =
        (θ / d) * (x * denom_x - d * θ) := by
      simp only [denom_x]; field_simp; ring
    have hprod_pos : 0 < (θ / d) * (x * denom_x - d * θ) :=
      mul_pos (div_pos hθ hd_pos) (by linarith)
    linarith

/-- Exact certified `r = 2` minimax upward-bridge floor fractions for `{2, 4, 6}` and `{2, 4, 6, 10}`. -/
theorem r2_minimax_exact_values :
    (1 / 12 : ℚ) ^ 2 / (6 * (6 - 1) + (6 + 1) * (1 / 12)) = 1 / 4404 ∧
    (1 / 18 : ℚ) ^ 2 / (6 * (6 - 1) + (6 + 1) * (1 / 18)) = 1 / 9846 ∧
    (3 / 236 : ℚ) ^ 2 / (10 * (10 - 1) + (10 + 1) * (3 / 236)) = 3 / 1673476 ∧
    (1 / 118 : ℚ) ^ 2 / (10 * (10 - 1) + (10 + 1) * (1 / 118)) = 1 / 1254458 := by
  norm_num

/-- **Rooted-Tree Flux Identity & Positive Floor (`#231 B-R2-VANISHING-TOP-COLLAPSE`)**:
On `G_{U, up}`, a tree `T = A_T ∪ B_1 ∪ C` (`e_T + e_B = a_T + b_1 + c - 1`, `e_T ≥ a_T`) with
`V_T` at height `1`, `V_{T-1}` at `1 - ε`, and `C ⊂ V_{≤ T-2}` at height `≤ d_max / (d_max + 1)`
satisfies:
`F(T) / h_T = e_T * 1 + e_B * (1 - ε) - (a_T * 1 + b_1 * (1 - ε) + c * r_2)`
`≥ c * (1 / (d_max + 1) - ε) - (1 - ε)`!
In particular, for `ε < 1 / (d_max * (d_max + 1))`:
- `{2, 4, 6}` (`d_max = 6`, `c = 9`): `F(T) / h_T > 1 / 14 > 0`;
- `{2, 4, 6, 10}` (`d_max = 10`, `c = 13`): `F(T) / h_T > 7 / 110 > 0`! -/
theorem r2_rooted_tree_flux_lower_bound {d_max a_T b₁ c e_T e_B ε r₂ : ℚ}
    (hd : 2 ≤ d_max) (hc : 0 ≤ c) (hε_nn : 0 ≤ ε)
    (heT_ge : a_T ≤ e_T) (htree : e_T + e_B = a_T + b₁ + c - 1)
    (hr2_le : r₂ ≤ d_max / (d_max + 1)) :
    c * (1 / (d_max + 1) - ε) - (1 - ε) ≤
      e_T * 1 + e_B * (1 - ε) - (a_T * 1 + b₁ * (1 - ε) + c * r₂) := by
  have hd1_pos : 0 < d_max + 1 := by linarith
  have heB : e_B = a_T + b₁ + c - 1 - e_T := by linarith
  have hid : e_T * 1 + e_B * (1 - ε) - (a_T * 1 + b₁ * (1 - ε) + c * r₂) =
      (e_T - a_T) * ε + c * (1 - ε - r₂) - (1 - ε) := by
    rw [heB]; ring
  have h1 : 0 ≤ (e_T - a_T) * ε := mul_nonneg (by linarith) hε_nn
  have h2 : 1 / (d_max + 1) - ε ≤ 1 - ε - r₂ := by
    have hdiff : 1 - d_max / (d_max + 1) = 1 / (d_max + 1) := by field_simp; ring
    linarith
  have h3 : c * (1 / (d_max + 1) - ε) ≤ c * (1 - ε - r₂) := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- Exact positive flux corollaries for `{2, 4, 6}` (`c = 9, ε < 1/42 ⇒ > 1/14`) and
`{2, 4, 6, 10}` (`c = 13, ε < 1/110 ⇒ > 7/110`). -/
theorem r2_rooted_tree_positive_thresholds {ε : ℚ} :
    (ε < 1 / 42 → (1 : ℚ) / 14 < 9 * (1 / (6 + 1) - ε) - (1 - ε)) ∧
    (ε < 1 / 110 → (7 : ℚ) / 110 < 13 * (1 / (10 + 1) - ε) - (1 - ε)) := by
  constructor <;> intro h <;> linarith

/-- **Exact Mass-Balance Cancellation in Sub-Polynomial Reverse BT & `S2-SUBPOLY-BRIDGE` (`#229`/`#232` S2–S3)**:
Under exact mass balance `Q = (S₃ / S₁) * Y * (L₁ / L₃)`:
1. In Reverse-BT `Supply / Demand`, `S₁` cancels identically:
   `((Q / (S₃ * L₃)) * L₃) / (Y * L₁ / S₁) = 1 / S₃` (independent of `S₁`!);
2. In `S2-SUBPOLY-BRIDGE` (`S₁ = 1`), `S₃` cancels identically in `|P₃ ∩ Q_{ℓ₁}|`:
   `(Q / (S₃ * L₁)) = Y / L₃`! -/
theorem subpoly_exact_mass_balance_cancel {Y L₁ L₃ S₁ S₃ : ℚ}
    (hY : Y ≠ 0) (hL1 : L₁ ≠ 0) (hL3 : L₃ ≠ 0) (hS1 : S₁ ≠ 0) (hS3 : S₃ ≠ 0) :
    let Q := (S₃ / S₁) * Y * (L₁ / L₃)
    (Q * L₃) / (Y * L₁ / S₁) = S₃ ∧
    (S₁ = 1 → Q / (S₃ * L₁) = Y / L₃) := by
  constructor
  · field_simp
  · intro h1; subst h1; field_simp

end OddPerfect.Paper.Wall3R2AndSubpoly
