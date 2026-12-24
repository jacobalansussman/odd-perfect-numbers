import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace OddPerfect.Paper.Wall3StarCollapse

/-- **Circular-Gap Pigeonhole Lemma (`#208 B-DENSE-SUBTREE-PACKING` Combinatorial Core)**:
If `m ≥ 1` nonnegative cyclic gaps `g : Fin m → ℕ` satisfy `∑ i, g i ≤ C * m`, then for ANY
window width `k : ℕ`, there exists a starting index `i₀ : Fin m` whose `k` consecutive cyclic gaps
have total length `≤ k * C`!
(Applying to the Euler tour of a spanning tree `T_C` of `C = A_C ∪ B_C` with `m = |B_C| ≥ b₀`,
`k = b₀ - 1`, and `C = 2 * 61 = 122` simple / `2 * 91 = 182` multi-edge produces a connected
subtree `T ⊂ T_C` containing `b₀` distinct vertices of `B_C` of size `|T| ≤ k * C + 1`!) -/
theorem euler_tour_arc_pigeonhole {m C k : ℕ} (hm : 0 < m)
    (g : Fin m → ℕ) (hsum : (∑ i : Fin m, g i) ≤ C * m) :
    ∃ i₀ : Fin m, (∑ j ∈ Finset.range k, g ⟨(i₀.val + j) % m, Nat.mod_lt _ hm⟩) ≤ k * C := by
  have : NeZero m := ⟨by omega⟩
  -- Double sum of all `m` cyclic windows of width `k` equals `k * ∑ i, g i`:
  have hdouble :
      (∑ i : Fin m, ∑ j ∈ Finset.range k, g ⟨(i.val + j) % m, Nat.mod_lt _ hm⟩) =
      k * ∑ i : Fin m, g i := by
    rw [Finset.sum_comm]
    have hshift : ∀ j ∈ Finset.range k,
        (∑ i : Fin m, g ⟨(i.val + j) % m, Nat.mod_lt _ hm⟩) = ∑ i : Fin m, g i := by
      intro j _
      refine Fintype.sum_equiv (Equiv.addRight (⟨j % m, Nat.mod_lt _ hm⟩ : Fin m))
        (fun i => g ⟨(i.val + j) % m, Nat.mod_lt _ hm⟩) g ?_
      intro i
      congr 1
      apply Fin.ext
      change (i.val + j) % m = (i.val + j % m) % m
      rw [Nat.add_mod_mod]
    rw [Finset.sum_congr rfl hshift]
    simp [Finset.sum_const, Finset.card_range]
  -- By contradiction, if every window exceeds `k * C`, their sum exceeds `m * (k * C)`:
  by_contra hnone
  push Not at hnone
  have hgt : ∀ i : Fin m, k * C + 1 ≤ ∑ j ∈ Finset.range k, g ⟨(i.val + j) % m, Nat.mod_lt _ hm⟩ :=
    fun i => hnone i
  have hsum_gt : m * (k * C + 1) ≤
      ∑ i : Fin m, ∑ j ∈ Finset.range k, g ⟨(i.val + j) % m, Nat.mod_lt _ hm⟩ := by
    calc m * (k * C + 1)
        = ∑ _i : Fin m, (k * C + 1) := by simp [Finset.sum_const, Fintype.card_fin]
      _ ≤ ∑ i : Fin m, ∑ j ∈ Finset.range k, g ⟨(i.val + j) % m, Nat.mod_lt _ hm⟩ :=
          Finset.sum_le_sum fun i _ => hgt i
  rw [hdouble] at hsum_gt
  have hbound : k * (∑ i : Fin m, g i) ≤ k * (C * m) := Nat.mul_le_mul_left k hsum
  have hmul_eq : m * (k * C + 1) = k * (C * m) + m := by ring
  omega

/-- Exact constant-size tree bounds from `euler_tour_arc_pigeonhole`:
- `{2, 4, 6}`: `b₀ ≤ 8` (`k = 7`), `C = 122` simple (`|T| ≤ 855`), `C = 182` multi (`|T| ≤ 1,275`);
- `{2, 4, 6, 10}`: `b₀ ≤ 12` (`k = 11`), `C = 1418` simple (`|T| ≤ 15,599`), `C = 2126` multi (`|T| ≤ 23,387`). -/
theorem dense_subtree_packing_constants :
    7 * (2 * 61) + 1 = 855 ∧
    7 * (2 * 91) + 1 = 1275 ∧
    11 * (2 * 709) + 1 = 15599 ∧
    11 * (2 * 1063) + 1 = 23387 := by
  decide

/-- **Horizontal Edges Inside `V_T` Are Flux-Free (`#207 B-UPWARD-HORIZ-TREE`)**:
For any tree `T = A ∪ B` (`A ⊂ V_T` at height `p`, `B ⊂ V_{T-1}` at height `q`) with
`e_hor + e_up = a + b - 1`, `F(T)/H = p * (e_hor + e_up) - (p * a + q * b) = (p - q) * b - p`. -/
theorem upward_horiz_tree_flux_identity (p q a b e_hor e_up : ℚ)
    (htree : e_hor + e_up = a + b - 1) :
    p * (e_hor + e_up) - (p * a + q * b) = (p - q) * b - p := by
  rw [htree]
  ring

/-- **2nd-Shell Height Quantization (`#213 B-2ND-SHELL-QUANT-MINIMAX` Part (i))**:
If `k ∈ ℕ` (`1 ≤ k ≤ Kmax`), `b₂ ∈ ℕ`, `e ∈ ℕ` (`2 ≤ e`), `0 < s < e`, and `b₂ * s = k * e - 1`,
then `b₂ ≥ k` and `e - s ≥ 1 / (Kmax : ℚ)`, hence `e / s ≥ (Kmax * e) / (Kmax * e - 1)`! -/
theorem second_shell_height_quantization {k Kmax b₂ e : ℕ} {s : ℚ}
    (hk1 : 1 ≤ k) (hkmax : k ≤ Kmax) (he : 2 ≤ e)
    (hs_pos : 0 < s) (hs_lt : s < (e : ℚ))
    (hbal : (b₂ : ℚ) * s = (k : ℚ) * (e : ℚ) - 1) :
    k ≤ b₂ ∧ (1 : ℚ) / (Kmax : ℚ) ≤ (e : ℚ) - s ∧
    ((Kmax : ℚ) * (e : ℚ)) / ((Kmax : ℚ) * (e : ℚ) - 1) ≤ (e : ℚ) / s := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hK_pos : (0 : ℚ) < (Kmax : ℚ) := by exact_mod_cast (by omega : 0 < Kmax)
  have he_pos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast (by omega : 0 < e)
  have hb2_ge : k ≤ b₂ := by
    by_contra hlt
    have hle : b₂ + 1 ≤ k := by omega
    have hle_q : ((b₂ : ℚ) + 1) ≤ (k : ℚ) := by exact_mod_cast hle
    have h1 : (b₂ : ℚ) * s < (b₂ : ℚ) * (e : ℚ) := by
      cases b₂ with
      | zero =>
        simp at hbal
        have hk1q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
        have he2q : (2 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
        nlinarith
      | succ n =>
        have hb_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
        exact mul_lt_mul_of_pos_left hs_lt hb_pos
    -- Since `b₂ ≤ k - 1`, `b₂ * e ≤ (k - 1) * e = k * e - e < k * e - 1` (since `e ≥ 2`)!
    have h2 : (b₂ : ℚ) * (e : ℚ) ≤ ((k : ℚ) - 1) * (e : ℚ) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt he_pos)
    have he2 : (2 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
    linarith
  have hgap : (1 : ℚ) / (Kmax : ℚ) ≤ (e : ℚ) - s := by
    have hk_le_b2 : (k : ℚ) ≤ (b₂ : ℚ) := by exact_mod_cast hb2_ge
    have h1 : (k : ℚ) * s ≤ (b₂ : ℚ) * s := mul_le_mul_of_nonneg_right hk_le_b2 (le_of_lt hs_pos)
    have h2 : (k : ℚ) * ((e : ℚ) - s) ≥ 1 := by linarith
    have hk_le_K : (k : ℚ) ≤ (Kmax : ℚ) := by exact_mod_cast hkmax
    have h3 : (Kmax : ℚ) * ((e : ℚ) - s) ≥ 1 := by nlinarith
    rw [div_le_iff₀ hK_pos]
    linarith
  have hratio : ((Kmax : ℚ) * (e : ℚ)) / ((Kmax : ℚ) * (e : ℚ) - 1) ≤ (e : ℚ) / s := by
    have hKe_gt1 : (0 : ℚ) < (Kmax : ℚ) * (e : ℚ) - 1 := by
      have hK1 : (1 : ℚ) ≤ (Kmax : ℚ) := by exact_mod_cast (by omega : 1 ≤ Kmax)
      have he2 : (2 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
      nlinarith
    rw [div_le_div_iff₀ hKe_gt1 hs_pos]
    have hs_le : s ≤ (e : ℚ) - 1 / (Kmax : ℚ) := by linarith
    have hmul : (Kmax : ℚ) * s ≤ (Kmax : ℚ) * (e : ℚ) - 1 := by
      have h1 : (Kmax : ℚ) * ((e : ℚ) - 1 / (Kmax : ℚ)) = (Kmax : ℚ) * (e : ℚ) - 1 := by
        field_simp
      nlinarith
    nlinarith
  exact ⟨hb2_ge, hgap, hratio⟩

/-- **Universal `s`-Free & `x`-Free Minimax Upward-Bridge Floor (`#213 B-2ND-SHELL-QUANT-MINIMAX` Part (ii))**:
For ANY `e ≥ 2`, `θ > 0`, and ANY ratio `x : ℚ` (`x = |V_T| / |V_{T-1}|`):
`max (θ - ((e : ℚ) + 1) * x) (((e : ℚ) - 1) * x) ≥ ((e : ℚ) - 1) / (2 * (e : ℚ)) * θ`! -/
theorem second_shell_quant_minimax_floor {e : ℕ} {θ x : ℚ} (he : 2 ≤ e) (hθ : 0 < θ) :
    (((e : ℚ) - 1) / (2 * (e : ℚ))) * θ ≤
      max (θ - ((e : ℚ) + 1) * x) (((e : ℚ) - 1) * x) := by
  have he_pos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast (by omega : 0 < e)
  have h2e_pos : (0 : ℚ) < 2 * (e : ℚ) := by linarith
  by_cases hx : x ≤ θ / (2 * (e : ℚ))
  · refine le_trans ?_ (le_max_left _ _)
    have h1 : ((e : ℚ) + 1) * x ≤ ((e : ℚ) + 1) * (θ / (2 * (e : ℚ))) :=
      mul_le_mul_of_nonneg_left hx (by linarith)
    have h2 : θ - ((e : ℚ) + 1) * (θ / (2 * (e : ℚ))) = (((e : ℚ) - 1) / (2 * (e : ℚ))) * θ := by
      field_simp; ring
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hgt : θ / (2 * (e : ℚ)) < x := lt_of_not_ge hx
    have he1_pos : (0 : ℚ) < (e : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
      linarith
    have h1 : ((e : ℚ) - 1) * (θ / (2 * (e : ℚ))) < ((e : ℚ) - 1) * x :=
      mul_lt_mul_of_pos_left hgt he1_pos
    have h2 : ((e : ℚ) - 1) * (θ / (2 * (e : ℚ))) = (((e : ℚ) - 1) / (2 * (e : ℚ))) * θ := by
      field_simp
    linarith

/-- Exact minimax upward-bridge floor values for `{2, 4, 6}` (`θ = 1/12` simple, `1/18` multi) and
`{2, 4, 6, 10}` (`e = 10`, `θ = 3/236` simple, `1/118` multi). -/
theorem second_shell_minimax_exact_values :
    (((6 : ℚ) - 1) / (2 * 6)) * (1 / 12) = 5 / 144 ∧
    (((4 : ℚ) - 1) / (2 * 4)) * (1 / 12) = 1 / 32 ∧
    (((2 : ℚ) - 1) / (2 * 2)) * (1 / 12) = 1 / 48 ∧
    (((6 : ℚ) - 1) / (2 * 6)) * (1 / 18) = 5 / 216 ∧
    (((4 : ℚ) - 1) / (2 * 4)) * (1 / 18) = 1 / 48 ∧
    (((2 : ℚ) - 1) / (2 * 2)) * (1 / 18) = 1 / 72 ∧
    (((10 : ℚ) - 1) / (2 * 10)) * (3 / 236) = 27 / 4720 ∧
    (((10 : ℚ) - 1) / (2 * 10)) * (1 / 118) = 9 / 2360 := by
  norm_num

/-- **3-Shell Star-Collapse Expectation Theorem (`#213 B-3SHELL-STAR-COLLAPSE`)**:
When `E_hor(V_{T-1}) = ∅`, global 2nd-shell gap `e - s ≥ 1 / (e_min - 1)` and upward parent lower
bound `avg_N_up ≥ e * (e_min - 1 - 1 / e)` per top vertex `v₀ ∈ V_T` yield the exact expectation
lower bound:
`avg_flux ≥ -1 + (e - s) * avg_N_up ≥ e - 1 - 1 / (e_min - 1)`!
In particular:
- `e = 6` (`∀ e_min ≥ 2`): `avg_flux ≥ 4 > 0`;
- `e = 4` (`∀ e_min ≥ 2`): `avg_flux ≥ 2 > 0`;
- `e = 10` (`∀ e_min ≥ 2`): `avg_flux ≥ 8 > 0`;
- `e = 2` (`∀ e_min ≥ 4`): `avg_flux ≥ 2/3 > 0`! -/
theorem three_shell_star_collapse_expectation {e e_min : ℕ} {s avg_N_up avg_flux : ℚ}
    (he : 2 ≤ e) (hemin : 2 ≤ e_min)
    (hgap : (1 : ℚ) / ((e_min : ℚ) - 1) ≤ (e : ℚ) - s)
    (hNup : (e : ℚ) * ((e_min : ℚ) - 1 - 1 / (e : ℚ)) ≤ avg_N_up)
    (hflux : -1 + ((e : ℚ) - s) * avg_N_up ≤ avg_flux) :
    (e : ℚ) - 1 - 1 / ((e_min : ℚ) - 1) ≤ avg_flux := by
  have he_pos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast (by omega : 0 < e)
  have he2 : (2 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
  have hem2 : (2 : ℚ) ≤ (e_min : ℚ) := by exact_mod_cast hemin
  have hem1_pos : (0 : ℚ) < (e_min : ℚ) - 1 := by linarith
  have h1e_le : (1 : ℚ) / (e : ℚ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ he_pos (by norm_num : (0 : ℚ) < 2)]; linarith
  have hN_nn : (0 : ℚ) ≤ (e : ℚ) * ((e_min : ℚ) - 1 - 1 / (e : ℚ)) :=
    mul_nonneg (le_of_lt he_pos) (by linarith)
  have hgap_pos : (0 : ℚ) < 1 / ((e_min : ℚ) - 1) := div_pos one_pos hem1_pos
  have hmul : (1 / ((e_min : ℚ) - 1)) * ((e : ℚ) * ((e_min : ℚ) - 1 - 1 / (e : ℚ))) ≤
      ((e : ℚ) - s) * avg_N_up := by
    refine le_trans (mul_le_mul_of_nonneg_left hNup (le_of_lt hgap_pos)) ?_
    exact mul_le_mul_of_nonneg_right hgap (le_trans hN_nn hNup)
  have hid : -1 + (1 / ((e_min : ℚ) - 1)) * ((e : ℚ) * ((e_min : ℚ) - 1 - 1 / (e : ℚ))) =
      (e : ℚ) - 1 - 1 / ((e_min : ℚ) - 1) := by
    field_simp
    ring
  linarith

/-- Exact positive flux corollaries of `three_shell_star_collapse_expectation` for
`e = 6` (`≥ 4`), `e = 4` (`≥ 2`), `e = 10` (`≥ 8`), and `e = 2, e_min ≥ 4` (`≥ 2/3`). -/
theorem three_shell_star_collapse_positive_corollaries {e_min : ℕ} (hemin : 2 ≤ e_min) :
    (4 : ℚ) ≤ (6 : ℚ) - 1 - 1 / ((e_min : ℚ) - 1) ∧
    (2 : ℚ) ≤ (4 : ℚ) - 1 - 1 / ((e_min : ℚ) - 1) ∧
    (8 : ℚ) ≤ (10 : ℚ) - 1 - 1 / ((e_min : ℚ) - 1) ∧
    (4 ≤ e_min → (2 : ℚ) / 3 ≤ (2 : ℚ) - 1 - 1 / ((e_min : ℚ) - 1)) := by
  have hem2 : (2 : ℚ) ≤ (e_min : ℚ) := by exact_mod_cast hemin
  have hem1_pos : (0 : ℚ) < (e_min : ℚ) - 1 := by linarith
  have hinv_le1 : 1 / ((e_min : ℚ) - 1) ≤ 1 := by
    rw [div_le_one hem1_pos]; linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  intro h4
  have hem4 : (4 : ℚ) ≤ (e_min : ℚ) := by exact_mod_cast h4
  have hinv_le3 : 1 / ((e_min : ℚ) - 1) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hem1_pos (by norm_num : (0 : ℚ) < 3)]; linarith
  linarith

end OddPerfect.Paper.Wall3StarCollapse
