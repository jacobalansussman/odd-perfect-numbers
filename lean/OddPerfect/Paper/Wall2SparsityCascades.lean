import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas

namespace OddPerfect.Paper.Wall2Sparsity

theorem k_tier_parseval_upward_chain {m : ℕ} (hm : 1 ≤ m) {C L : ℚ}
    (hC : 1 ≤ C) (hCL : C ≤ L) (S : ℕ → ℚ)
    (hS0 : 1 ≤ S 0) (hSnn : ∀ i, 0 ≤ S i)
    (hstep : ∀ i < m, S (i + 1) ≤ (C / L) * S i ∨ (S (i + 1)) ^ 2 ≤ C ^ 2 * S i) :
    S m ≤ (C / L) * S 0 ∨ (S m) ^ 2 ≤ C ^ 4 * S 0 := by
  have hLpos : 0 < L := by linarith
  have hCpos : 0 < C := by linarith
  have hCL1 : C / L ≤ 1 := (div_le_one hLpos).mpr hCL
  have hCL_nn : 0 ≤ C / L := div_nonneg (le_of_lt hCpos) (le_of_lt hLpos)
  have hC24 : C ^ 2 ≤ C ^ 4 := by
    have h1 : 1 ≤ C ^ 2 := by nlinarith
    have h2 : C ^ 2 * 1 ≤ C ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
    linarith [show C ^ 2 * C ^ 2 = C ^ 4 by ring]
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rcases hstep 0 (by omega) with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ?_
        have := mul_le_mul_of_nonneg_right hC24 (hSnn 0)
        linarith
    | succ k =>
      have hprev := ih (by omega) (fun i hi => hstep i (by omega))
      have hcur := hstep (k + 1) (by omega)
      have hSk1_nn := hSnn (k + 1)
      have hSk2_nn := hSnn (k + 2)
      rcases hcur with hlin | hsqrt
      · rcases hprev with hp_lin | hp_sq
        · refine Or.inl ?_
          have h1 : (C / L) * S (k + 1) ≤ (C / L) * ((C / L) * S 0) :=
            mul_le_mul_of_nonneg_left hp_lin hCL_nn
          have h2 : (C / L) * ((C / L) * S 0) ≤ (C / L) * S 0 := by nlinarith [hS0]
          linarith
        · refine Or.inr ?_
          have h1 : (S (k + 2)) ^ 2 ≤ ((C / L) * S (k + 1)) ^ 2 := by nlinarith
          have h2 : ((C / L) * S (k + 1)) ^ 2 = (C / L) ^ 2 * (S (k + 1)) ^ 2 := by ring
          have h3 : (C / L) ^ 2 ≤ 1 := by nlinarith
          have h4 : (C / L) ^ 2 * (S (k + 1)) ^ 2 ≤ (S (k + 1)) ^ 2 := by nlinarith [sq_nonneg (S (k + 1))]
          linarith
      · rcases hprev with hp_lin | hp_sq
        · refine Or.inr ?_
          have h1 : C ^ 2 * S (k + 1) ≤ C ^ 2 * ((C / L) * S 0) :=
            mul_le_mul_of_nonneg_left hp_lin (sq_nonneg C)
          have h2 : C ^ 2 * ((C / L) * S 0) ≤ C ^ 2 * S 0 := by
            have hCLs : (C / L) * S 0 ≤ S 0 := by nlinarith [hS0]
            exact mul_le_mul_of_nonneg_left hCLs (sq_nonneg C)
          have h3 : C ^ 2 * S 0 ≤ C ^ 4 * S 0 :=
            mul_le_mul_of_nonneg_right hC24 (hSnn 0)
          linarith
        · refine Or.inr ?_
          -- `(S (k+2))^4 ≤ C^4 * (S (k+1))^2 ≤ C^8 * S 0 ≤ (C^4 * S 0)^2`:
          have hsq4 : ((S (k + 2)) ^ 2) ^ 2 ≤ (C ^ 4 * S 0) ^ 2 := by
            have h1 : ((S (k + 2)) ^ 2) ^ 2 ≤ (C ^ 2 * S (k + 1)) ^ 2 := by nlinarith [sq_nonneg (S (k + 2))]
            have h2 : (C ^ 2 * S (k + 1)) ^ 2 = C ^ 4 * (S (k + 1)) ^ 2 := by ring
            have h3 : C ^ 4 * (S (k + 1)) ^ 2 ≤ C ^ 4 * (C ^ 4 * S 0) :=
              mul_le_mul_of_nonneg_left hp_sq (by positivity)
            have h4 : C ^ 4 * (C ^ 4 * S 0) ≤ (C ^ 4 * S 0) ^ 2 := by
              have hS0sq : S 0 ≤ (S 0) ^ 2 := by nlinarith [hS0]
              have hC8 : (0 : ℚ) ≤ C ^ 8 := by positivity
              have heq1 : C ^ 4 * (C ^ 4 * S 0) = C ^ 8 * S 0 := by ring
              have heq2 : (C ^ 4 * S 0) ^ 2 = C ^ 8 * (S 0) ^ 2 := by ring
              rw [heq1, heq2]
              exact mul_le_mul_of_nonneg_left hS0sq hC8
            linarith
          nlinarith [sq_nonneg (S (k + 2)), hS0]

theorem k_tier_parseval_cycle_kill {m : ℕ} (hm : 1 ≤ m) {C L D : ℚ}
    (hC : 1 ≤ C) (hCL : C ≤ L) (hD_gt : C ^ 2 < D)
    (S : ℕ → ℚ) (hS0 : 1 ≤ S 0) (hSnn : ∀ i, 0 ≤ S i)
    (hstep : ∀ i < m, S (i + 1) ≤ (C / L) * S i ∨ (S (i + 1)) ^ 2 ≤ C ^ 2 * S i)
    (hrev : D * S 0 ≤ S m) : False := by
  have hLpos : 0 < L := by linarith
  have hCpos : 0 < C := by linarith
  have hCL1 : C / L ≤ 1 := (div_le_one hLpos).mpr hCL
  have hD_gt1 : 1 < D := by nlinarith
  rcases k_tier_parseval_upward_chain hm hC hCL S hS0 hSnn hstep with hlin | hsq
  · nlinarith [hS0]
  · have hD2 : C ^ 4 < D ^ 2 := by
      have hC2_nn : 0 ≤ C ^ 2 := sq_nonneg C
      have hlt := mul_lt_mul'' hD_gt hD_gt hC2_nn hC2_nn
      linarith [show C ^ 2 * C ^ 2 = C ^ 4 by ring, show D * D = D ^ 2 by ring]
    have hDS0_nn : 0 ≤ D * S 0 := by nlinarith [hS0]
    have hsq1 : (D * S 0) ^ 2 ≤ (S m) ^ 2 := by
      have hmul := mul_le_mul hrev hrev hDS0_nn (hSnn m)
      linarith [show (D * S 0) * (D * S 0) = (D * S 0) ^ 2 by ring, show S m * S m = (S m) ^ 2 by ring]
    have hsq2 : D ^ 2 * S 0 ≤ (D * S 0) ^ 2 := by
      have hS0sq : S 0 ≤ (S 0) ^ 2 := by nlinarith [hS0]
      have := mul_le_mul_of_nonneg_left hS0sq (sq_nonneg D)
      linarith [show D ^ 2 * (S 0) ^ 2 = (D * S 0) ^ 2 by ring]
    nlinarith [hS0]

/-- **Sparsity-Adjusted Cross-Modulus Gauss-Period Ladder (`#212 R30-3`)**:
Define `η_L3(x₁, e₃, σ) = ((x₁ - 4*e₃) - 8*σ) / (8 * (x₁ - e₃ - σ))`.
For ANY Core-Cone parameters `e₃ > 0`, `x₁ > 4*e₃`, and ANY `0 ≤ σ₁ < σ₂ < x₁ - e₃`:
1. `η_L3(x₁, e₃, σ₁) < 1 / 8` strictly!
2. `η_L3(x₁, e₃, σ₂) < η_L3(x₁, e₃, σ₁)` (strictly decreasing in polynomial sparsity `σ`,
   confirming `σ = 0` is the sharpest universal threshold!).
3. If `σ > (x₁ - 4*e₃) / 8`, then `η_L3 < 0` (Level 3 alone kills `σ > (x₁ - 4*e₃)/8`!). -/
def etaL3 (x₁ e₃ σ : ℚ) : ℚ :=
  ((x₁ - 4 * e₃) - 8 * σ) / (8 * (x₁ - e₃ - σ))

theorem cross_modulus_etaL3_bounds {x₁ e₃ σ₁ σ₂ : ℚ}
    (he3 : 0 < e₃) (hx1 : 4 * e₃ < x₁)
    (hσ1_nn : 0 ≤ σ₁) (hσ12 : σ₁ < σ₂) (hσ2_lt : σ₂ < x₁ - e₃) :
    etaL3 x₁ e₃ σ₁ < 1 / 8 ∧
    etaL3 x₁ e₃ σ₂ < etaL3 x₁ e₃ σ₁ ∧
    ((x₁ - 4 * e₃) / 8 < σ₂ → etaL3 x₁ e₃ σ₂ < 0) := by
  unfold etaL3
  have hd1 : 0 < 8 * (x₁ - e₃ - σ₁) := by linarith
  have hd2 : 0 < 8 * (x₁ - e₃ - σ₂) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hd1 (by norm_num : (0 : ℚ) < 8)]
    linarith
  · rw [div_lt_div_iff₀ hd2 hd1]
    -- Numerator of difference is `8 * (σ₂ - σ₁) * (-7*x₁ + 4*e₃) < 0`!
    have hdiff : ((x₁ - 4 * e₃) - 8 * σ₂) * (8 * (x₁ - e₃ - σ₁)) -
        ((x₁ - 4 * e₃) - 8 * σ₁) * (8 * (x₁ - e₃ - σ₂)) =
        8 * (σ₂ - σ₁) * (-7 * x₁ + 4 * e₃) := by ring
    have hneg : 8 * (σ₂ - σ₁) * (-7 * x₁ + 4 * e₃) < 0 := by nlinarith
    linarith
  · intro hgt
    exact div_neg_of_neg_of_pos (by linarith) hd2

/-- **Exact Core-Cone Critical Fractions (`#212 R30-3`, `#217 R31-2`)** on `S2-COMPLETE-SPARSE-T3`
(`x₁ = 21/2, e₁ = 3, x₃ = 25/2, e₃ = 1`):
- `η_L3(0) = 13/152 < 1/8`;
- `η_L3(1/2) = 5/144` (at top of `SRC-H` sparsity window `σ = (e₁ - 2*e₃)/2 = 1/2`);
- `η_L2(0) = (3*x₁ - 4*e₃) / (8*(x₁ - e₃)) = 55/152 < 3/8`;
- Level-3 polynomial-sparsity kill threshold `(x₁ - 4*e₃)/8 = 13/16`;
- Weak `SUB-BDH` critical variance exponent `γ_crit = e₃ / x₁ = 2/21` (strictly below `γ_SRC-H = 4/21`
  and `γ_cap = 10/21`)! -/
theorem sparse_t3_exact_critical_fractions :
    etaL3 (21 / 2) 1 0 = 13 / 152 ∧
    etaL3 (21 / 2) 1 (1 / 2) = 5 / 144 ∧
    (3 * (21 / 2 : ℚ) - 4 * 1) / (8 * ((21 / 2 : ℚ) - 1)) = 55 / 152 ∧
    ((21 / 2 : ℚ) - 4 * 1) / 8 = 13 / 16 ∧
    (1 : ℚ) / (21 / 2) = 2 / 21 := by
  unfold etaL3
  norm_num

/-- **Core Wall-2 Cone Unconditional Bombieri–Vinogradov Level (`#206 R29-3`)**:
Whenever `0 < e₃`, `2 * e₃ ≤ e₁`, and `e₁ + 2 * e₃ ≤ x₁`, we have `e₃ ≤ x₁ / 4 < x₁ / 2`! -/
theorem core_cone_bv_level_le_quarter {x₁ e₁ e₃ : ℚ}
    (he3 : 0 < e₃) (hpk : 2 * e₃ ≤ e₁) (hcone : e₁ + 2 * e₃ ≤ x₁) :
    e₃ ≤ x₁ / 4 ∧ e₃ < x₁ / 2 := by
  constructor <;> linarith

end OddPerfect.Paper.Wall2Sparsity
