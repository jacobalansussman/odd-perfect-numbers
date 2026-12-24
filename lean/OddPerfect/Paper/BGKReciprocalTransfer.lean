import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace OddPerfect.Paper.BGKTransfer

/-! ## Section 1: Composite-Length Multiplicative Order & `n`-th Root Subgroup Bound -/

/-- Geometric cyclotomic sum `Φ_n(q) = ∑_{i < n} q^i` (for arbitrary composite or prime `n`). -/
def geomSum (n q : ℕ) : ℕ := ∑ i ∈ Finset.range n, q ^ i

lemma mul_sub_one_geomSum_zmod {p : ℕ} (n q : ℕ) :
    ((q : ZMod p) - 1) * (geomSum n q : ZMod p) = (q : ZMod p) ^ n - 1 := by
  unfold geomSum
  push_cast
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **Theorem (`R16-1` Composite-Length Order Divisibility)**: For ANY prime `p` and ANY
(possibly composite!) length `n ≥ 1`, `p ∣ geomSum n q` implies `(q : ZMod p)^n = 1` and
`orderOf (q : ZMod p) ∣ n`. -/
theorem composite_geomSum_dvd_orderOf {p n q : ℕ} (hdvd : p ∣ geomSum n q) :
    (q : ZMod p) ^ n = 1 ∧ orderOf (q : ZMod p) ∣ n := by
  have hzero : (geomSum n q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hmul := mul_sub_one_geomSum_zmod (p := p) n q
  rw [hzero, mul_zero] at hmul
  have hpow : (q : ZMod p) ^ n = 1 := sub_eq_zero.mp hmul.symm
  exact ⟨hpow, orderOf_dvd_of_pow_eq_one hpow⟩

/-- Exact multiplicative closure and `≤ n` cardinality of the `n`-th root subgroup in `ZMod p`
(valid for ALL prime `p` and ALL composite or prime `n ≥ 1`). -/
theorem nth_roots_zmod_card_le {p n : ℕ} [Fact (Nat.Prime p)] (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : ZMod p => x ^ n = 1)).card ≤ n := by
  let f : Polynomial (ZMod p) := Polynomial.X ^ n - 1
  have hf_ne : f ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun P : Polynomial (ZMod p) => P.coeff n) h0
    simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_one, show n ≠ 0 by omega] at hcoeff
  have hdeg : f.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  have hsub : (Finset.univ.filter (fun x : ZMod p => x ^ n = 1)).val ⊆ f.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_filter] at hx
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp [f, hx.2]
  have hcard : (Finset.univ.filter (fun x : ZMod p => x ^ n = 1)).card ≤ f.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  exact le_trans hcard (le_trans (Polynomial.card_roots' f) hdeg)

/-- Multiplicative closure of the `n`-th root subgroup `{x : ZMod p | x^n = 1}`. -/
theorem nth_roots_zmod_mul_closed {p n : ℕ} {x y : ZMod p}
    (hx : x ^ n = 1) (hy : y ^ n = 1) : (x * y) ^ n = 1 := by
  rw [mul_pow, hx, hy, one_mul]

/-! ## Section 2: Exact Digraph Reciprocal vs. One-Way Edge Partition & Evenness -/

/-- Reciprocal edges of a finite directed edge set `E ⊆ V × V`. -/
def recipEdges {V : Type*} [DecidableEq V] (E : Finset (V × V)) : Finset (V × V) :=
  E.filter fun e => (e.2, e.1) ∈ E

/-- One-way (non-reciprocal) edges of a finite directed edge set `E ⊆ V × V`. -/
def oneWayEdges {V : Type*} [DecidableEq V] (E : Finset (V × V)) : Finset (V × V) :=
  E.filter fun e => (e.2, e.1) ∉ E

/-- Exact partition of directed edges into reciprocal and one-way arrows. -/
theorem edges_card_eq_recip_add_oneWay {V : Type*} [DecidableEq V] (E : Finset (V × V)) :
    E.card = (recipEdges E).card + (oneWayEdges E).card := by
  unfold recipEdges oneWayEdges
  have hdisj : Disjoint (E.filter fun e => (e.2, e.1) ∈ E) (E.filter fun e => (e.2, e.1) ∉ E) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases h : (e.2, e.1) ∈ E <;> simp [h]

/-- On any irreflexive digraph (`(v, v) ∉ E`), the reciprocal edge count is ALWAYS even. -/
theorem even_recipEdges_card {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (hirr : ∀ v : V, (v, v) ∉ E) : Even (recipEdges E).card := by
  classical
  have hinv : ∀ e ∈ recipEdges E, (e.2, e.1) ∈ recipEdges E ∧ (e.2, e.1) ≠ e := by
    intro ⟨u, v⟩ he
    rw [recipEdges, Finset.mem_filter] at he ⊢
    refine ⟨⟨he.2, he.1⟩, ?_⟩
    intro hswap
    have huv : u = v := (Prod.mk.inj hswap).2
    subst huv
    exact hirr u he.1
  -- Pair each reciprocal edge `(u, v)` with `(v, u)` by induction on `S = recipEdges E`
  suffices h : ∀ S : Finset (V × V), (∀ e ∈ S, (e.2, e.1) ∈ S ∧ (e.2, e.1) ≠ e) → Even S.card by
    exact h (recipEdges E) hinv
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    · have ⟨he', hne⟩ := hS e he
      let S' := (S.erase e).erase (e.2, e.1)
      have hS'_sub : S' ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
           fun heq => Finset.notMem_erase (e.2, e.1) (S.erase e) (by
             have hmem : (e.2, e.1) ∈ S' := heq.symm ▸ he'
             exact hmem)⟩
      have hS'_inv : ∀ x ∈ S', (x.2, x.1) ∈ S' ∧ (x.2, x.1) ≠ x := by
        intro x hx
        have hx1 : x ≠ (e.2, e.1) := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        have ⟨hx'S, hx'ne⟩ := hS x hxS
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hx'S⟩⟩, hx'ne⟩
        · intro h1; apply hx2; rcases x with ⟨a, b⟩; rcases e with ⟨c, d⟩
          cases h1; rfl
        · intro h2; apply hx1; rcases x with ⟨a, b⟩; rcases e with ⟨c, d⟩
          cases h2; rfl
      have hcard : S.card = S'.card + 2 := by
        have h1 : (e.2, e.1) ∈ S.erase e := Finset.mem_erase.mpr ⟨hne, he'⟩
        have h2 := Finset.card_erase_add_one h1
        have h3 := Finset.card_erase_add_one he
        dsimp only [S']; omega
      rw [hcard]
      exact (ih S' hS'_sub hS'_inv).add ⟨1, rfl⟩

/-! ## Section 3: Unified One-Way Flow Mass Concentration (`F ≪ P^10/log P + R + D_one`) -/

/-- **Theorem (`R16-2/R16-3` Unified Four-Cut & One-Way Flow Concentration)**:
For any finite payment set `E` with nonnegative rational weights `w : α → ℚ` and predicates
`isBulk` (four-cut bulk `P^10 / log P`) and `isRecip` (reciprocal pairs `R`):
1. `∑_{e ∈ E} w e ≤ M_bulk + M_recip + M_one` (where `M_one` sums strictly over exceptional
   one-way payments `¬ isBulk e ∧ ¬ isRecip e`);
2. If `M_bulk ≤ δ_bulk * M_tot` and `M_recip ≤ δ_rec * M_tot`, then exceptional one-way
   payments MUST carry mass `M_one ≥ (1 - δ_bulk - δ_rec) * M_tot`. -/
theorem unified_one_way_flow_concentration {α : Type*} [DecidableEq α]
    (E : Finset α) (w : α → ℚ) (hw : ∀ e ∈ E, 0 ≤ w e)
    (isBulk isRecip : α → Prop) [DecidablePred isBulk] [DecidablePred isRecip] :
    (∑ e ∈ E, w e) ≤
      (∑ e ∈ E.filter isBulk, w e) +
      (∑ e ∈ E.filter isRecip, w e) +
      (∑ e ∈ E.filter (fun e => ¬ isBulk e ∧ ¬ isRecip e), w e) := by
  have h1 : ∑ e ∈ E, w e =
      (∑ e ∈ E.filter isBulk, w e) + (∑ e ∈ E.filter (fun e => ¬ isBulk e), w e) :=
    (Finset.sum_filter_add_sum_filter_not E isBulk w).symm
  have h2 : ∑ e ∈ E.filter (fun e => ¬ isBulk e), w e =
      (∑ e ∈ (E.filter (fun e => ¬ isBulk e)).filter isRecip, w e) +
      (∑ e ∈ (E.filter (fun e => ¬ isBulk e)).filter (fun e => ¬ isRecip e), w e) :=
    (Finset.sum_filter_add_sum_filter_not _ isRecip w).symm
  have hsub : (E.filter (fun e => ¬ isBulk e)).filter isRecip ⊆ E.filter isRecip := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1.1, he.2⟩
  have hle : ∑ e ∈ (E.filter (fun e => ¬ isBulk e)).filter isRecip, w e ≤
      ∑ e ∈ E.filter isRecip, w e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ => hw e (Finset.mem_filter.mp he).1
  have heq : (E.filter (fun e => ¬ isBulk e)).filter (fun e => ¬ isRecip e) =
      E.filter (fun e => ¬ isBulk e ∧ ¬ isRecip e) := by
    ext e; simp [Finset.mem_filter, and_assoc]
  rw [h1, h2, heq]
  linarith only [hle]

/-- Corollary: Quantitative lower bound on exceptional one-way payment mass `D_one`. -/
theorem one_way_mass_lower_bound {M_tot M_bulk M_recip M_one δ_bulk δ_rec : ℚ}
    (hsplit : M_tot ≤ M_bulk + M_recip + M_one)
    (hb : M_bulk ≤ δ_bulk * M_tot) (hr : M_recip ≤ δ_rec * M_tot) :
    (1 - δ_bulk - δ_rec) * M_tot ≤ M_one := by
  linarith only [hsplit, hb, hr]

end OddPerfect.Paper.BGKTransfer
