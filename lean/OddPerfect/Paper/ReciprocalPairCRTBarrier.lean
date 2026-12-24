import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace OddPerfect.Paper.ReciprocalPairCRT

/-- **Step 1 (Cyclotomic Roots Over `ZMod p`)**:
For any prime `p` and `d ≥ 1`, `Φ_d(X) ∈ (ZMod p)[X]` has at most `φ(d)` roots in `ZMod p`. -/
theorem cyclotomic_roots_zmod_card_le_totient (p d : ℕ) [Fact (Nat.Prime p)] :
    ((Finset.univ : Finset (ZMod p)).filter fun x =>
      (Polynomial.cyclotomic d (ZMod p)).eval x = 0).card ≤ Nat.totient d := by
  have hne : Polynomial.cyclotomic d (ZMod p) ≠ 0 := Polynomial.cyclotomic_ne_zero d (ZMod p)
  have hdeg : (Polynomial.cyclotomic d (ZMod p)).natDegree = Nat.totient d :=
    Polynomial.natDegree_cyclotomic d (ZMod p)
  have hsub : (Finset.univ.filter fun x : ZMod p =>
      (Polynomial.cyclotomic d (ZMod p)).eval x = 0) ⊆
      (Polynomial.cyclotomic d (ZMod p)).roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hx
  calc (Finset.univ.filter fun x : ZMod p =>
          (Polynomial.cyclotomic d (ZMod p)).eval x = 0).card
      ≤ (Polynomial.cyclotomic d (ZMod p)).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (Polynomial.cyclotomic d (ZMod p)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Polynomial.cyclotomic d (ZMod p)).natDegree := Polynomial.card_roots' _
    _ = Nat.totient d := hdeg

/-- **Step 2 (Exact Interval Congruence Fiber Bound)**:
For any modulus `M ≥ 1`, `r : ZMod M`, and `Q_max : ℕ`, at most `Q_max / M + 1` integers
`q ∈ [1, Q_max]` satisfy `(q : ZMod M) = r`. -/
theorem interval_mod_fiber_card_le {M Q_max : ℕ} (hM : 1 ≤ M) (r : ZMod M) :
    ((Finset.Icc 1 Q_max).filter fun (q : ℕ) => (q : ZMod M) = r).card ≤ Q_max / M + 1 := by
  have hMpos : 0 < M := by omega
  have : NeZero M := ⟨by omega⟩
  have hcard : ((Finset.Icc 1 Q_max).filter fun (q : ℕ) => (q : ZMod M) = r).card ≤
      (Finset.range (Q_max / M + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun q => q / M) ?_ ?_
    · intro q hq
      have hqle : q ≤ Q_max := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hqle))
    · intro q₁ hq₁ q₂ hq₂ hdiv
      have hr1 : (q₁ : ZMod M) = r := (Finset.mem_filter.mp hq₁).2
      have hr2 : (q₂ : ZMod M) = r := (Finset.mem_filter.mp hq₂).2
      have hmod : q₁ % M = q₂ % M := by
        have hz : (q₁ : ZMod M) = (q₂ : ZMod M) := hr1.trans hr2.symm
        have hv := congrArg ZMod.val hz
        simpa [ZMod.val_natCast] using hv
      have h1 := Nat.div_add_mod q₁ M
      have h2 := Nat.div_add_mod q₂ M
      dsimp only at hdiv
      rw [← h1, ← h2, hdiv, hmod]
  simpa [Finset.card_range] using hcard

/-- **Step 3 (`Theorem R35-2` — Unconditional Exact CRT Reciprocal-Pair Bound)**:
For any prime `p` (`Fact p.Prime`), `d_p ≥ 1` with `Nat.Coprime p d_p`, `d_q ≥ 1`, and `Q_max : ℕ`:
`# { q ∈ [1, Q_max] | q ≡ 1 [MOD d_p] ∧ Φ_{d_q}(q) ≡ 0 [MOD p] } ≤ φ(d_q) * (Q_max / (p * d_p) + 1)`! -/
theorem crt_reciprocal_pair_count_le (p d_p d_q Q_max : ℕ) [Fact (Nat.Prime p)]
    (hdp : 1 ≤ d_p) (hcop : Nat.Coprime p d_p) :
    ((Finset.Icc 1 Q_max).filter fun (q : ℕ) =>
      q % d_p = 1 % d_p ∧ (Polynomial.cyclotomic d_q (ZMod p)).eval (q : ZMod p) = 0).card ≤
    Nat.totient d_q * (Q_max / (p * d_p) + 1) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hM : 1 ≤ p * d_p := Nat.mul_pos hp_pos (by omega)
  let S := (Finset.Icc 1 Q_max).filter fun (q : ℕ) =>
    q % d_p = 1 % d_p ∧ (Polynomial.cyclotomic d_q (ZMod p)).eval (q : ZMod p) = 0
  let R_p := (Finset.univ : Finset (ZMod p)).filter fun x =>
    (Polynomial.cyclotomic d_q (ZMod p)).eval x = 0
  let crt := ZMod.chineseRemainder hcop
  let R_M : Finset (ZMod (p * d_p)) := R_p.image fun x => crt.symm (x, (1 : ZMod d_p))
  have hR_M_card : R_M.card ≤ Nat.totient d_q :=
    le_trans Finset.card_image_le (cyclotomic_roots_zmod_card_le_totient p d_q)
  -- Every `q ∈ S` maps into `R_M` under `q ↦ (q : ZMod (p * d_p))`:
  have hcover : S ⊆ R_M.biUnion fun r =>
      (Finset.Icc 1 Q_max).filter fun (q : ℕ) => (q : ZMod (p * d_p)) = r := by
    intro q hq
    have hqIcc : q ∈ Finset.Icc 1 Q_max := (Finset.mem_filter.mp hq).1
    have hqmod : q % d_p = 1 % d_p := (Finset.mem_filter.mp hq).2.1
    have hqroot : (Polynomial.cyclotomic d_q (ZMod p)).eval (q : ZMod p) = 0 :=
      (Finset.mem_filter.mp hq).2.2
    have hq_dp : (q : ZMod d_p) = 1 := by
      have : NeZero d_p := ⟨by omega⟩
      simpa using (ZMod.natCast_eq_natCast_iff' q 1 d_p).mpr hqmod
    have hcrt_eq : crt (q : ZMod (p * d_p)) = ((q : ZMod p), (1 : ZMod d_p)) := by
      rw [map_natCast]
      exact Prod.ext rfl hq_dp
    have hq_mem_RM : (q : ZMod (p * d_p)) ∈ R_M := by
      refine Finset.mem_image.mpr ⟨(q : ZMod p), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqroot⟩
      · rw [← hcrt_eq, crt.symm_apply_apply]
    exact Finset.mem_biUnion.mpr ⟨(q : ZMod (p * d_p)), hq_mem_RM,
      Finset.mem_filter.mpr ⟨hqIcc, rfl⟩⟩
  calc S.card
      ≤ (R_M.biUnion fun r =>
          (Finset.Icc 1 Q_max).filter fun (q : ℕ) => (q : ZMod (p * d_p)) = r).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ r ∈ R_M, ((Finset.Icc 1 Q_max).filter fun (q : ℕ) => (q : ZMod (p * d_p)) = r).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ R_M, (Q_max / (p * d_p) + 1) :=
        Finset.sum_le_sum fun r _ => interval_mod_fiber_card_le hM r
    _ = R_M.card * (Q_max / (p * d_p) + 1) := by simp [Finset.sum_const]
    _ ≤ Nat.totient d_q * (Q_max / (p * d_p) + 1) := Nat.mul_le_mul_right _ hR_M_card

end OddPerfect.Paper.ReciprocalPairCRT
