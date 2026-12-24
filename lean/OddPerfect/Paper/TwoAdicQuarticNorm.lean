import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Basic

namespace OddPerfect.Paper.TwoAdicQuarticNorm

/-- **Case 3 Kill (`gcd(3, 5) = 1`)**: `μ_5 ∩ (μ_3 \ {1}) = ∅` in ANY monoid! -/
theorem a54_1_mu5_disjoint_mu3_nontriv {M : Type*} [Monoid M] {u : M}
    (h5 : u ^ 5 = 1) (h3 : u ^ 3 = 1) : u = 1 := by
  have h2 : u ^ 2 = 1 := by
    have hmul : u ^ 3 * u ^ 2 = 1 := by simpa [← pow_add] using h5
    rwa [h3, one_mul] at hmul
  have hmul2 : u ^ 2 * u = 1 := by simpa [← pow_succ] using h3
  rwa [h2, one_mul] at hmul2

/-! ### Exact `ℤ[ω]/(8)` Ring Arithmetic (`ω^2 + ω + 1 = 0`, representing `a + b*ω` as `(a, b)`) -/

/-- Element `(a, b)` represents `a + b * ω ∈ ℤ[ω]/(8)` with `ω^2 = -ω - 1`. -/
abbrev ZOmega8 := ZMod 8 × ZMod 8

/-- Multiplication in `ℤ[ω]/(8)`: `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω`. -/
def mulO8 (x y : ZOmega8) : ZOmega8 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Galois conjugation in `ℤ[ω]/(8)`: `conj(a + bω) = a + bω^2 = (a - b) - bω`. -/
def conjO8 (x : ZOmega8) : ZOmega8 :=
  (x.1 - x.2, -x.2)

/-- Norm `N_{ℤ[ω]/ℤ}(a + bω) = a^2 - a*b + b^2 ∈ ZMod 8`. -/
def normO8 (x : ZOmega8) : ZMod 8 :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Multiplicativity of `normO8`: `N(x * y) = N(x) * N(y)` in `ZMod 8`. -/
theorem normO8_mul (x y : ZOmega8) :
    normO8 (mulO8 x y) = normO8 x * normO8 y := by
  simp only [normO8, mulO8]
  ring

/-- `x * conj(x) = (N(x), 0)` in `ℤ[ω]/(8)`. -/
theorem mulO8_conjO8 (x : ZOmega8) :
    mulO8 x (conjO8 x) = (normO8 x, 0) := by
  ext <;> simp only [mulO8, conjO8, normO8] <;> ring

/-- Exact norm of `1 + 4ω`: `N(1 + 4ω) = 13 ≡ 5 (mod 8)`. -/
theorem normO8_one_add_four_omega : normO8 (1, 4) = 5 := by
  decide

/-- Every unit of `ZMod 8` squares to `1`. -/
theorem zmod8_unit_sq_eq_one (u : ZMod 8) (hu : IsUnit u) : u ^ 2 = 1 := by
  rcases hu with ⟨⟨v, w, hvw, _⟩, rfl⟩
  revert v w hvw
  decide

/-- Exhaustive count of units in `ℤ[ω]/(8)`: exactly `48` of the `64` elements have unit norm! -/
theorem zomega8_unit_count_eq_48 :
    ((Finset.univ : Finset ZOmega8).filter fun x => (normO8 x).val % 2 = 1).card = 48 := by
  decide

/-- **Theorem A54.1 Galois-Closure Norm Obstruction (`Case 5b`)**:
In `ℤ[ω]/(8)`:
1. For EVERY unit `z` (`IsUnit (normO8 z)`), `normO8 ((1 + 4ω) * z^2) = 5`;
2. For EVERY unit `x` (`IsUnit (normO8 x)`), `normO8 (x * conj(x)) = 1 ≠ 5`;
3. For EVERY norm-1 element `u` (`normO8 u = 1`, including `conj(x) / x`),
   `u ≠ (1 + 4ω) * z^2` for ALL units `z`;
4. For EVERY unit `x` and EVERY unit `z`, `x * conj(x) ≠ (1 + 4ω) * z^2`.
Thus neither `conj(θ)/θ` nor `θ * conj(θ)` ever lies in `(1 + 4ω) * (ℚ_2(ω)×)^2`! -/
theorem a54_1_galois_closure_norm_obstruction :
    (∀ z : ZOmega8, IsUnit (normO8 z) → normO8 (mulO8 (1, 4) (mulO8 z z)) = 5) ∧
    (∀ x : ZOmega8, IsUnit (normO8 x) → normO8 (mulO8 x (conjO8 x)) = 1) ∧
    (∀ u z : ZOmega8, normO8 u = 1 → IsUnit (normO8 z) → u ≠ mulO8 (1, 4) (mulO8 z z)) ∧
    (∀ x z : ZOmega8, IsUnit (normO8 x) → IsUnit (normO8 z) →
      mulO8 x (conjO8 x) ≠ mulO8 (1, 4) (mulO8 z z)) := by
  have h1 : ∀ z : ZOmega8, IsUnit (normO8 z) → normO8 (mulO8 (1, 4) (mulO8 z z)) = 5 := by
    intro z hz
    rw [normO8_mul, normO8_mul, normO8_one_add_four_omega, ← sq, zmod8_unit_sq_eq_one _ hz, mul_one]
  have h2 : ∀ x : ZOmega8, IsUnit (normO8 x) → normO8 (mulO8 x (conjO8 x)) = 1 := by
    intro x hx
    rw [mulO8_conjO8]
    have hnx : normO8 (normO8 x, 0) = (normO8 x) ^ 2 := by simp only [normO8]; ring
    rw [hnx]
    exact zmod8_unit_sq_eq_one _ hx
  have h5ne1 : (1 : ZMod 8) ≠ 5 := by decide
  refine ⟨h1, h2, ?_, ?_⟩
  · intro u z hu hz heq
    have hn := congrArg normO8 heq
    rw [hu, h1 z hz] at hn
    exact h5ne1 hn
  · intro x z hx hz heq
    have hn := congrArg normO8 heq
    rw [h2 x hx, h1 z hz] at hn
    exact h5ne1 hn

/-! ### Transitive-Orbit Block Imprimitivity (`Case 5b`: `(2, 1, 1)` Impossible!) -/

/-- **Equal-Size Block Imprimitivity Theorem**:
If a group `G` acts transitively on a finite set `X` and acts on `Y` so that `r : X → Y` is
`G`-equivariant (`∀ g x, r (g • x) = g • r x`), then any two nonempty fibers `r⁻¹(y₁)` and
`r⁻¹(y₂)` have the EXACT same cardinality! -/
theorem a54_1_transitive_fibers_equal_card
    {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction.IsPretransitive G X]
    [Fintype X] [DecidableEq Y]
    (r : X → Y) (hequiv : ∀ (g : G) (x : X), r (g • x) = g • r x)
    {y₁ y₂ : Y} (x₁ : X) (hx₁ : r x₁ = y₁) (x₂ : X) (hx₂ : r x₂ = y₂) :
    (Finset.univ.filter fun x : X => r x = y₁).card =
    (Finset.univ.filter fun x : X => r x = y₂).card := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₁ x₂
  have hgy : g • y₁ = y₂ := by
    rw [← hx₁, ← hequiv g x₁, hg, hx₂]
  refine Finset.card_bij (fun x _ => g • x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hequiv g x, hx, hgy]
  · intro a _ b _ hab
    exact MulAction.injective g hab
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hequiv g⁻¹ x, hx, ← hgy, inv_smul_smul]

/-- **Corollary (`Theorem A54.1 Case 5b` Kill of ALL `9/9` `(2, 1, 1)` `𝔽_4[w]` Survivors)**:
Under any `G`-equivariant reduction map `r : X → Y` on a transitive `G`-set `X`, NO pair of
fibers can have sizes `2` and `1` simultaneously (in particular, root-multiplicity partition
`(2, 1, 1)` is impossible for ANY transitive 4-element Galois orbit!). -/
theorem a54_1_imprimitivity_not_2_1_1
    {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction.IsPretransitive G X]
    [Fintype X] [DecidableEq Y]
    (r : X → Y) (hequiv : ∀ (g : G) (x : X), r (g • x) = g • r x)
    (y₁ y₂ : Y)
    (h1 : (Finset.univ.filter fun x : X => r x = y₁).card = 2)
    (h2 : (Finset.univ.filter fun x : X => r x = y₂).card = 1) :
    False := by
  have hne1 : (Finset.univ.filter fun x : X => r x = y₁).Nonempty := Finset.card_pos.mp (by omega)
  have hne2 : (Finset.univ.filter fun x : X => r x = y₂).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₁, hx₁⟩ := hne1
  obtain ⟨x₂, hx₂⟩ := hne2
  have heq := a54_1_transitive_fibers_equal_card r hequiv
    x₁ (Finset.mem_filter.mp hx₁).2 x₂ (Finset.mem_filter.mp hx₂).2
  omega

end OddPerfect.Paper.TwoAdicQuarticNorm
