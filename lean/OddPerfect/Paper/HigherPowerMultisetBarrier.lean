import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OddPerfect.Paper.KFoldCollisionBarrier

open scoped BigOperators

namespace OddPerfect.Paper.HigherPowerMultiset

/-- Pascal monotonicity of `Nat.choose (N + d - 1) d` in `d` (for `1 ≤ N`). -/
lemma choose_multiset_mono_right {N d₁ d₂ : ℕ} (hN : 1 ≤ N) (hd : d₁ ≤ d₂) :
    Nat.choose (N + d₁ - 1) d₁ ≤ Nat.choose (N + d₂ - 1) d₂ := by
  induction hd with
  | refl => exact le_rfl
  | @step m hm ih =>
    have heq : N + (m + 1) - 1 = (N + m - 1) + 1 := by omega
    rw [heq, Nat.choose_succ_succ]
    omega

/-- Pascal monotonicity of `Nat.choose (N + d - 1) d` in `N` (for `1 ≤ N₁`). -/
lemma choose_multiset_mono_left {N₁ N₂ d : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    Nat.choose (N₁ + d - 1) d ≤ Nat.choose (N₂ + d - 1) d := by
  refine Nat.choose_le_choose d ?_
  omega

/-- Pure-`ℕ` exact identity: `6 * Nat.choose (N + 2) 3 = N * (N + 1) * (N + 2)`. -/
lemma six_mul_choose_add_two_three (N : ℕ) :
    6 * Nat.choose (N + 2) 3 = N * (N + 1) * (N + 2) := by
  induction N with
  | zero => decide
  | succ n ih =>
    have hstep : Nat.choose (n + 1 + 2) 3 = Nat.choose (n + 2) 2 + Nat.choose (n + 2) 3 := by
      have : n + 1 + 2 = (n + 2) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    have htwo : 2 * Nat.choose (n + 2) 2 = (n + 1) * (n + 2) := by
      clear ih hstep
      induction n with
      | zero => decide
      | succ m ihm =>
        have h2 : Nat.choose (m + 1 + 2) 2 = Nat.choose (m + 2) 1 + Nat.choose (m + 2) 2 := by
          have : m + 1 + 2 = (m + 2) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        rw [h2, Nat.choose_one_right]
        linarith
    linarith

/-- Pure-`ℕ` exact identity: `2 * Nat.choose (d + 2) d = (d + 1) * (d + 2)`. -/
lemma two_mul_choose_add_two_self (d : ℕ) :
    2 * Nat.choose (d + 2) d = (d + 1) * (d + 2) := by
  have hsymm : Nat.choose (d + 2) d = Nat.choose (d + 2) 2 := by
    have h := Nat.choose_symm (n := d + 2) (k := d) (by omega)
    have hsub : d + 2 - d = 2 := by omega
    rw [hsub] at h
    exact h.symm
  rw [hsymm]
  clear hsymm
  induction d with
  | zero => decide
  | succ m ih =>
    have h2 : Nat.choose (m + 1 + 2) 2 = Nat.choose (m + 2) 1 + Nat.choose (m + 2) 2 := by
      have : m + 1 + 2 = (m + 2) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    rw [h2, Nat.choose_one_right]
    linarith

/-- If `d ≥ 3`, `N ≥ 3`, and `Nat.choose (N + d - 1) d ≤ ℓ`, then `N^3 ≤ 6 * ℓ` and `d^2 ≤ 2 * ℓ`. -/
lemma cube_and_sq_bounds_of_choose_le {N d ℓ : ℕ} (hN : 3 ≤ N) (hd : 3 ≤ d)
    (hch : Nat.choose (N + d - 1) d ≤ ℓ) :
    N ^ 3 ≤ 6 * ℓ ∧ d ^ 2 ≤ 2 * ℓ := by
  have h1 : Nat.choose (N + 2) 3 ≤ ℓ := by
    have hm := choose_multiset_mono_right (N := N) (d₁ := 3) (d₂ := d) (by omega) hd
    have heq : N + 3 - 1 = N + 2 := by omega
    rw [heq] at hm
    exact le_trans hm hch
  have hN3 : N ^ 3 ≤ 6 * ℓ := by
    have hid := six_mul_choose_add_two_three N
    have hpoly : N ^ 3 ≤ N * (N + 1) * (N + 2) := by nlinarith
    omega
  have h2 : Nat.choose (d + 2) d ≤ ℓ := by
    have hm := choose_multiset_mono_left (N₁ := 3) (N₂ := N) (d := d) (by omega) hN
    have heq : 3 + d - 1 = d + 2 := by omega
    rw [heq] at hm
    exact le_trans hm hch
  have hd2 : d ^ 2 ≤ 2 * ℓ := by
    have hid := two_mul_choose_add_two_self d
    have hpoly : d ^ 2 ≤ (d + 1) * (d + 2) := by nlinarith
    omega
  exact ⟨hN3, hd2⟩

/-- **Interval Multiplicity Cap (`Q < p^2`)**:
For any `d`, at most `2` integer exponents `k` satisfy `Q^d < p^k ≤ Q^(d+1)`. -/
lemma interval_pow_card_le_two {p Q d : ℕ} (hp : 2 ≤ p) (hQlt : Q < p ^ 2)
    (I : Finset ℕ) (hI : ∀ k ∈ I, Q ^ d < p ^ k ∧ p ^ k ≤ Q ^ (d + 1)) :
    I.card ≤ 2 := by
  by_contra hgt
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  set kmin := I.min' hne
  have hkmin_mem : kmin ∈ I := Finset.min'_mem I hne
  have hkmin_lo : Q ^ d < p ^ kmin := (hI kmin hkmin_mem).1
  have hsub : I ⊆ {kmin, kmin + 1} := by
    intro k hk
    have hge : kmin ≤ k := Finset.min'_le I k hk
    have hlt : k < kmin + 2 := by
      by_contra hge2
      have hpow_ge : p ^ (kmin + 2) ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_hi : p ^ k ≤ Q ^ (d + 1) := (hI k hk).2
      have hmul : Q ^ d * Q < p ^ kmin * p ^ 2 := by
        nlinarith [Nat.zero_le (Q ^ d), Nat.zero_le Q]
      have hpow_eq : p ^ (kmin + 2) = p ^ kmin * p ^ 2 := by ring
      have hq_eq : Q ^ (d + 1) = Q ^ d * Q := by ring
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard : I.card ≤ ({kmin, kmin + 1} : Finset ℕ).card := Finset.card_le_card hsub
  have hpair : ({kmin, kmin + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

/-- **Union of Interval Exponents**:
If `∀ k ∈ S, Q^a < p^k ≤ Q^b` (`a ≤ b`, `Q < p^2`, `p ≥ 2`), then `S.card ≤ 2 * (b - a)`. -/
lemma multi_interval_pow_card_le {p Q a b : ℕ} (hp : 2 ≤ p) (hQpos : 1 ≤ Q) (hQlt : Q < p ^ 2)
    (S : Finset ℕ) (hS : ∀ k ∈ S, Q ^ a < p ^ k ∧ p ^ k ≤ Q ^ b) :
    S.card ≤ 2 * (b - a) := by
  have hcover : S ⊆ (Finset.Ico a b).biUnion fun d =>
      S.filter fun k => Q ^ d < p ^ k ∧ p ^ k ≤ Q ^ (d + 1) := by
    intro k hk
    have hlo := (hS k hk).1
    have hhi := (hS k hk).2
    -- Find largest `d < b` with `Q^d < p^k`:
    have hab : a < b := by
      by_contra hba
      have hpow_le : Q ^ b ≤ Q ^ a := Nat.pow_le_pow_right hQpos (by omega)
      omega
    -- Induction on `b - a` or direct existential witness for `d ∈ [a, b)`:
    have hex : ∃ d ∈ Finset.Ico a b, Q ^ d < p ^ k ∧ p ^ k ≤ Q ^ (d + 1) := by
      -- Let `Dset = (Finset.Ico a b).filter (fun d => Q^d < p^k)`:
      set Dset := (Finset.Ico a b).filter fun d => Q ^ d < p ^ k
      have ha_mem : a ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hab⟩, hlo⟩
      set dmax := Dset.max' ⟨a, ha_mem⟩
      have hdmax_mem : dmax ∈ Dset := Finset.max'_mem Dset ⟨a, ha_mem⟩
      have hdmax_ico : dmax ∈ Finset.Ico a b := (Finset.mem_filter.mp hdmax_mem).1
      have hdmax_lo : Q ^ dmax < p ^ k := (Finset.mem_filter.mp hdmax_mem).2
      refine ⟨dmax, hdmax_ico, hdmax_lo, ?_⟩
      by_contra hgt
      have hdlt : dmax + 1 < b := by
        have hltb : dmax < b := (Finset.mem_Ico.mp hdmax_ico).2
        by_cases heq : dmax + 1 = b
        · rw [heq] at hgt; omega
        · omega
      have hmem1 : dmax + 1 ∈ Dset := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hdmax_ico).1; omega, hdlt⟩, by omega⟩
      have hle := Finset.le_max' Dset (dmax + 1) hmem1
      omega
    obtain ⟨d, hd, h1, h2⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hk, h1, h2⟩⟩
  calc S.card
      ≤ ((Finset.Ico a b).biUnion fun d =>
          S.filter fun k => Q ^ d < p ^ k ∧ p ^ k ≤ Q ^ (d + 1)).card := Finset.card_le_card hcover
    _ ≤ ∑ d ∈ Finset.Ico a b, (S.filter fun k => Q ^ d < p ^ k ∧ p ^ k ≤ Q ^ (d + 1)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Finset.Ico a b, 2 := Finset.sum_le_sum fun d _ =>
        interval_pow_card_le_two hp hQlt _ (fun k hk => (Finset.mem_filter.mp hk).2)
    _ = 2 * (b - a) := by simp [Finset.sum_const, Nat.card_Ico, mul_comm]

lemma two_mul_D_mul_M_le_six_mul_ell {D M ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hD : D ^ 2 ≤ 2 * ℓ) (hM : M ^ 3 ≤ 6 * ℓ) :
    2 * D * M ≤ 6 * ℓ := by
  have hpow : (2 * D * M) ^ 6 ≤ (6 * ℓ) ^ 6 := by
    have h1 : (2 * D * M) ^ 6 = 64 * (D ^ 2) ^ 3 * (M ^ 3) ^ 2 := by ring
    have hD3 : (D ^ 2) ^ 3 ≤ (2 * ℓ) ^ 3 := Nat.pow_le_pow_left hD 3
    have hM2 : (M ^ 3) ^ 2 ≤ (6 * ℓ) ^ 2 := Nat.pow_le_pow_left hM 2
    have hprod : 64 * (D ^ 2) ^ 3 * (M ^ 3) ^ 2 ≤ 64 * (2 * ℓ) ^ 3 * (6 * ℓ) ^ 2 := by
      have hstep1 : 64 * (D ^ 2) ^ 3 ≤ 64 * (2 * ℓ) ^ 3 := Nat.mul_le_mul_left 64 hD3
      exact Nat.mul_le_mul hstep1 hM2
    have h6 : 64 * (2 * ℓ) ^ 3 * (6 * ℓ) ^ 2 = 18432 * ℓ ^ 5 := by ring
    have hℓ5 : ℓ ^ 5 ≤ ℓ ^ 6 := Nat.pow_le_pow_right hℓ (by omega)
    have hfinal : 18432 * ℓ ^ 5 ≤ 46656 * ℓ ^ 6 := by omega
    have hrhs : (6 * ℓ) ^ 6 = 46656 * ℓ ^ 6 := by ring
    omega
  exact le_of_pow_le_pow_left₀ (by omega : 6 ≠ 0) (Nat.zero_le _) hpow

/-- Pure-`ℕ` hockey-stick sum: `∑ j ∈ range (d + 1), Nat.choose (n + j) j = Nat.choose (n + 1 + d) d`. -/
lemma hockey_stick_choose (n d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), Nat.choose (n + j) j = Nat.choose (n + 1 + d) d := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + (m + 1) = (n + 1 + m) + 1 := by omega
    have h2 : n + (m + 1) = n + 1 + m := by omega
    rw [h1, Nat.choose_succ_succ, h2]

/-- Self-contained cardinality formula for `Finset.sym`:
For any `s : Finset α` and `d ≥ 1`, `(s.sym d).card = Nat.choose (s.card + d - 1) d`. -/
lemma finset_card_sym_eq_choose {α : Type*} [DecidableEq α] (s : Finset α) :
    ∀ d : ℕ, 1 ≤ d → (s.sym d).card = Nat.choose (s.card + d - 1) d := by
  refine Finset.induction_on s ?_ ?_
  · intro d hd
    have hemp : (∅ : Finset α).sym d = ∅ := Finset.sym_eq_empty.mpr ⟨by omega, rfl⟩
    rw [hemp, Finset.card_empty, Finset.card_empty]
    symm
    exact Nat.choose_eq_zero_of_lt (by omega)
  · intro a t ha ih d hd
    have hcard_ins : ((insert a t).sym d).card =
        ∑ i : Fin (d + 1), (t.sym (d - i.val)).card := by
      have hcard1 : Fintype.card ((insert a t).sym d) =
          Fintype.card (Σ i : Fin (d + 1), t.sym (d - i.val)) :=
        Fintype.card_congr (Finset.symInsertEquiv ha)
      simpa [Fintype.card_coe, Fintype.card_sigma] using hcard1
    have hsum_range : (∑ i : Fin (d + 1), (t.sym (d - i.val)).card) =
        ∑ j ∈ Finset.range (d + 1), (t.sym j).card := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (t.sym (d - i)).card)]
      refine Finset.sum_bij (fun i _ => d - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_range] at hi₁ hi₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; rfl
    rw [hcard_ins, hsum_range, Finset.card_insert_of_notMem ha]
    cases ht : t.card with
    | zero =>
      have hte : t = ∅ := Finset.card_eq_zero.mp ht
      subst hte
      rw [Finset.sum_range_succ']
      have hzero : ∑ k ∈ Finset.range d, ((∅ : Finset α).sym (k + 1)).card = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Finset.sym_eq_empty.mpr ⟨by omega, rfl⟩, Finset.card_empty]
      rw [hzero, zero_add, Finset.sym_zero, Finset.card_singleton]
      have : 0 + 1 + d - 1 = d := by omega
      rw [this, Nat.choose_self]
    | succ n =>
      have hterm : ∀ j ∈ Finset.range (d + 1), (t.sym j).card = Nat.choose (n + j) j := by
        intro j _
        cases j with
        | zero => simp [Finset.sym_zero]
        | succ j' =>
          rw [ih (j' + 1) (by omega), ht]
          congr 1; omega
      rw [Finset.sum_congr rfl hterm, hockey_stick_choose n d]
      congr 1; omega

/-- **Step 1 (Multiset-Pigeonhole Subgroup Cap)**:
If `S` is a Finset of primes `≤ Q`, `1 ≤ d`, `Q^d < M`, and `H : Finset (ZMod M)` has size `≤ ℓ`
and contains `((m.val.prod : ℕ) : ZMod M)` for every `m ∈ S.sym d`, then
`Nat.choose (S.card + d - 1) d ≤ ℓ`! -/
theorem multiset_pigeonhole_subgroup_cap
    (S : Finset ℕ) {Q M d ℓ : ℕ} (hd : 1 ≤ d)
    (hS_prime : ∀ q ∈ S, Nat.Prime q)
    (hS_le : ∀ q ∈ S, q ≤ Q)
    (hQ_pow : Q ^ d < M)
    (H : Finset (ZMod M)) (hH_card : H.card ≤ ℓ)
    (hH_mem : ∀ m ∈ S.sym d, ((m.val.prod : ℕ) : ZMod M) ∈ H) :
    Nat.choose (S.card + d - 1) d ≤ ℓ := by
  have : NeZero M := ⟨by omega⟩
  -- The map `m ↦ ((m.val.prod : ℕ) : ZMod M)` is injective on `S.sym d`:
  have hinj : Set.InjOn (fun m : Sym ℕ d => ((m.val.prod : ℕ) : ZMod M)) (S.sym d) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm1_mem : ∀ q ∈ m₁.val, q ∈ S := fun q hq => (Finset.mem_sym_iff.mp hm₁) q hq
    have hm2_mem : ∀ q ∈ m₂.val, q ∈ S := fun q hq => (Finset.mem_sym_iff.mp hm₂) q hq
    have hprod_le : ∀ m : Multiset ℕ, (∀ q ∈ m, q ≤ Q) → m.prod ≤ Q ^ m.card := by
      intro m
      refine Multiset.induction_on m ?_ ?_
      · intro _; simp
      · intro a s ih hm
        rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact Nat.mul_le_mul (hm a (Multiset.mem_cons_self a s))
          (ih fun q hq => hm q (Multiset.mem_cons_of_mem hq))
    have h1_lt : m₁.val.prod < M := lt_of_le_of_lt
      (by simpa [m₁.prop] using hprod_le m₁.val fun q hq => hS_le q (hm1_mem q hq)) hQ_pow
    have h2_lt : m₂.val.prod < M := lt_of_le_of_lt
      (by simpa [m₂.prop] using hprod_le m₂.val fun q hq => hS_le q (hm2_mem q hq)) hQ_pow
    have hval_eq : m₁.val.prod = m₂.val.prod := by
      have hz := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1_lt, ZMod.val_natCast_of_lt h2_lt] at hz
      exact hz
    have hmult_eq : m₁.val = m₂.val :=
      OddPerfect.Paper.KFoldCollision.prime_multiset_prod_inj
        (fun q hq => hS_prime q (hm1_mem q hq))
        (fun q hq => hS_prime q (hm2_mem q hq))
        hval_eq
    exact Subtype.ext hmult_eq
  have hcard_le : (S.sym d).card ≤ H.card :=
    Finset.card_le_card_of_injOn (fun m : Sym ℕ d => ((m.val.prod : ℕ) : ZMod M))
      hH_mem hinj
  rw [← finset_card_sym_eq_choose S d hd]
  exact le_trans hcard_le hH_card

/-- Helper: if `H : Finset (ZMod M)` contains `1`, is closed under multiplication, and contains
`(q : ZMod M)` for every `q ∈ S`, then `((m.val.prod : ℕ) : ZMod M) ∈ H` for every `m ∈ S.sym d`. -/
lemma subgroup_contains_sym_prod {M d : ℕ} (S : Finset ℕ) (H : Finset (ZMod M))
    (h1 : (1 : ZMod M) ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)
    (hS : ∀ q ∈ S, (q : ZMod M) ∈ H) :
    ∀ m ∈ S.sym d, ((m.val.prod : ℕ) : ZMod M) ∈ H := by
  intro m hm
  have hmem : ∀ q ∈ m.val, q ∈ S := fun q hq => (Finset.mem_sym_iff.mp hm) q hq
  revert hmem
  refine Multiset.induction_on m.val ?_ ?_
  · intro _; simpa using h1
  · intro a s ih hmem
    rw [Multiset.prod_cons, Nat.cast_mul]
    refine hmul _ (hS a (hmem a (Multiset.mem_cons_self a s))) _ ?_
    exact ih fun q hq => hmem q (Multiset.mem_cons_of_mem hq)

/-- **Step 2 (`Theorem R28-1 Piece 3` Universal Higher-Power Sum Bound `≤ 14 * ℓ`)**:
For ANY `p ≥ 2`, `Q ≥ 2` with `Q < p^2`, `ℓ ≥ 1`, `K : ℕ`, and ANY sequence `N : ℕ → ℕ` such that
for every `k ∈ Finset.Icc 2 K`:
- `N k ≤ ℓ`;
- `∀ d ≥ 1, Q^d < p^k → Nat.choose (N k + d - 1) d ≤ ℓ`;
- `N k > 0 → p^k ≤ Q^ℓ`;
we have the exact universal bound:
`∑ k ∈ Finset.Icc 2 K, N k ≤ 14 * ℓ` (strictly sharpening `15 * ℓ`!). -/
theorem higher_power_sum_le_14_mul_ell {p Q ℓ K : ℕ}
    (hp : 2 ≤ p) (hQ : 2 ≤ Q) (hQlt : Q < p ^ 2) (hℓ : 1 ≤ ℓ)
    (N : ℕ → ℕ)
    (hN_le : ∀ k ∈ Finset.Icc 2 K, N k ≤ ℓ)
    (hN_choose : ∀ k ∈ Finset.Icc 2 K, ∀ d : ℕ, 1 ≤ d → Q ^ d < p ^ k →
      Nat.choose (N k + d - 1) d ≤ ℓ)
    (hN_pos_ub : ∀ k ∈ Finset.Icc 2 K, 0 < N k → p ^ k ≤ Q ^ ℓ) :
    ∑ k ∈ Finset.Icc 2 K, N k ≤ 14 * ℓ := by
  set I := Finset.Icc 2 K
  set A1 := I.filter fun k => p ^ k ≤ Q ^ 2
  set A2 := I.filter fun k => Q ^ 2 < p ^ k ∧ p ^ k ≤ Q ^ 3
  set A3 := I.filter fun k => Q ^ 3 < p ^ k ∧ 3 ≤ N k
  set A4 := I.filter fun k => Q ^ 3 < p ^ k ∧ 1 ≤ N k ∧ N k ≤ 2
  -- Cover all nonzero terms of `I` by `A1 ∪ A2 ∪ A3 ∪ A4`:
  have hsum_le : ∑ k ∈ I, N k ≤
      (∑ k ∈ A1, N k) + (∑ k ∈ A2, N k) + (∑ k ∈ A3, N k) + (∑ k ∈ A4, N k) := by
    have hpt : ∀ k ∈ I, N k ≤
        (if k ∈ A1 then N k else 0) + (if k ∈ A2 then N k else 0) +
        (if k ∈ A3 then N k else 0) + (if k ∈ A4 then N k else 0) := by
      intro k hk
      by_cases h1 : p ^ k ≤ Q ^ 2
      · have hmem : k ∈ A1 := Finset.mem_filter.mpr ⟨hk, h1⟩; simp only [hmem, ↓reduceIte]; omega
      · by_cases h2 : p ^ k ≤ Q ^ 3
        · have hmem : k ∈ A2 := Finset.mem_filter.mpr ⟨hk, by omega, h2⟩; simp only [hmem, ↓reduceIte]; omega
        · by_cases h0 : N k = 0
          · simp [h0]
          · by_cases h3 : 3 ≤ N k
            · have hmem : k ∈ A3 := Finset.mem_filter.mpr ⟨hk, by omega, h3⟩; simp only [hmem, ↓reduceIte]; omega
            · have hmem : k ∈ A4 := Finset.mem_filter.mpr ⟨hk, by omega, by omega, by omega⟩
              simp only [hmem, ↓reduceIte]; omega
    have hsum_filt : ∀ (P : ℕ → Prop) [DecidablePred P],
        (∑ k ∈ I, if k ∈ I.filter P then N k else 0) = ∑ k ∈ I.filter P, N k := by
      intro P _
      rw [← Finset.sum_filter]
      congr 1; ext k; simp
    calc ∑ k ∈ I, N k
        ≤ ∑ k ∈ I, ((if k ∈ A1 then N k else 0) + (if k ∈ A2 then N k else 0) +
            (if k ∈ A3 then N k else 0) + (if k ∈ A4 then N k else 0)) := Finset.sum_le_sum hpt
      _ = (∑ k ∈ I, if k ∈ A1 then N k else 0) + (∑ k ∈ I, if k ∈ A2 then N k else 0) +
          (∑ k ∈ I, if k ∈ A3 then N k else 0) + (∑ k ∈ I, if k ∈ A4 then N k else 0) := by
          simp [Finset.sum_add_distrib]
      _ = (∑ k ∈ A1, N k) + (∑ k ∈ A2, N k) + (∑ k ∈ A3, N k) + (∑ k ∈ A4, N k) := by
          rw [hsum_filt, hsum_filt, hsum_filt, hsum_filt]
  -- Piece A1: `p^k ≤ Q^2 < p^4` ⇒ `k ∈ {2, 3}` ⇒ `A1.card ≤ 2` ⇒ `∑ A1 ≤ 2 * ℓ`:
  have hA1 : ∑ k ∈ A1, N k ≤ 2 * ℓ := by
    have hsub : A1 ⊆ {2, 3} := by
      intro k hk
      have hkI := (Finset.mem_filter.mp hk).1
      have hle := (Finset.mem_filter.mp hk).2
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hkI).1
      have hq2 : Q ^ 2 < p ^ 4 := by
        have h1 : Q ^ 2 < (p ^ 2) ^ 2 := by nlinarith
        have h2 : (p ^ 2) ^ 2 = p ^ 4 := by ring
        omega
      have hklt4 : k < 4 := by
        by_contra hge4
        have hpow : p ^ 4 ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard : A1.card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
    calc ∑ k ∈ A1, N k
        ≤ ∑ _k ∈ A1, ℓ := Finset.sum_le_sum fun k hk => hN_le k (Finset.mem_filter.mp hk).1
      _ = A1.card * ℓ := by simp [Finset.sum_const]
      _ ≤ 2 * ℓ := Nat.mul_le_mul_right ℓ hcard
  -- Piece A2: `Q^2 < p^k ≤ Q^3` ⇒ `A2.card ≤ 2` ⇒ `∑ A2 ≤ 2 * ℓ`:
  have hA2 : ∑ k ∈ A2, N k ≤ 2 * ℓ := by
    have hcard : A2.card ≤ 2 := interval_pow_card_le_two hp hQlt A2
      (fun k hk => (Finset.mem_filter.mp hk).2)
    calc ∑ k ∈ A2, N k
        ≤ ∑ _k ∈ A2, ℓ := Finset.sum_le_sum fun k hk => hN_le k (Finset.mem_filter.mp hk).1
      _ = A2.card * ℓ := by simp [Finset.sum_const]
      _ ≤ 2 * ℓ := Nat.mul_le_mul_right ℓ hcard
  -- Piece A3: `Q^3 < p^k ∧ 3 ≤ N k` ⇒ `∑ A3 ≤ 6 * ℓ` via 6th-power `ℕ` bound:
  have hA3 : ∑ k ∈ A3, N k ≤ 6 * ℓ := by
    by_cases hne : A3.Nonempty
    · -- Maximum `N k` on `A3`:
      set kmaxN := A3.max' hne
      have hN_exists : ∃ M, (∀ k ∈ A3, N k ≤ M) ∧ M ^ 3 ≤ 6 * ℓ := by
        obtain ⟨km, hkm, hmax⟩ := Finset.exists_max_image A3 N hne
        refine ⟨N km, hmax, ?_⟩
        have hkmI := (Finset.mem_filter.mp hkm).1
        have hkm_lo := (Finset.mem_filter.mp hkm).2.1
        have hkm_N3 := (Finset.mem_filter.mp hkm).2.2
        have hch := hN_choose km hkmI 3 (by omega) hkm_lo
        exact (cube_and_sq_bounds_of_choose_le hkm_N3 le_rfl hch).1
      -- Maximum `k` on `A3`, hence maximum `d` with `Q^d < p^k`:
      set ktop := A3.max' hne
      have hktop_mem : ktop ∈ A3 := Finset.max'_mem A3 hne
      have hktopI := (Finset.mem_filter.mp hktop_mem).1
      have hktop_lo := (Finset.mem_filter.mp hktop_mem).2.1
      have hktop_N3 := (Finset.mem_filter.mp hktop_mem).2.2
      have hktop_ub : p ^ ktop ≤ Q ^ ℓ := hN_pos_ub ktop hktopI (by omega)
      -- Find largest `D` with `Q^D < p^ktop`:
      set Dset := (Finset.Icc 3 ℓ).filter fun d => Q ^ d < p ^ ktop
      have h3_mem : 3 ∈ Dset := by
        have h3le : 3 ≤ ℓ := by
          have hpow : Q ^ 3 < Q ^ ℓ := lt_of_lt_of_le hktop_lo hktop_ub
          by_contra hlt
          have : Q ^ ℓ ≤ Q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h3le⟩, hktop_lo⟩
      set D := Dset.max' ⟨3, h3_mem⟩
      have hD_mem : D ∈ Dset := Finset.max'_mem Dset ⟨3, h3_mem⟩
      have hD_ge3 : 3 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hD_mem).1).1
      have hD_leℓ : D ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hD_mem).1).2
      have hD_lo : Q ^ D < p ^ ktop := (Finset.mem_filter.mp hD_mem).2
      have hD_hi : p ^ ktop ≤ Q ^ (D + 1) := by
        by_contra hgt
        have hD1_le : D + 1 ≤ ℓ := by
          by_cases heq : D = ℓ
          · rw [heq] at hD_lo; omega
          · omega
        have hmem1 : D + 1 ∈ Dset := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hD1_le⟩, by omega⟩
        have := Finset.le_max' Dset (D + 1) hmem1
        omega
      have hD_sq : D ^ 2 ≤ 2 * ℓ := by
        have hch := hN_choose ktop hktopI D (by omega) hD_lo
        exact (cube_and_sq_bounds_of_choose_le hktop_N3 hD_ge3 hch).2
      have hA3_card : A3.card ≤ 2 * D := by
        have hcard1 := multi_interval_pow_card_le (a := 3) (b := D + 1) hp (by omega) hQlt A3 (fun k hk => by
          refine ⟨(Finset.mem_filter.mp hk).2.1, ?_⟩
          have hle_k : k ≤ ktop := Finset.le_max' A3 k hk
          exact le_trans (Nat.pow_le_pow_right (by omega) hle_k) hD_hi)
        omega
      obtain ⟨M, hM_le, hM_cube⟩ := hN_exists
      calc ∑ k ∈ A3, N k
          ≤ ∑ _k ∈ A3, M := Finset.sum_le_sum hM_le
        _ = A3.card * M := by simp [Finset.sum_const]
        _ ≤ (2 * D) * M := Nat.mul_le_mul_right M hA3_card
        _ ≤ 6 * ℓ := two_mul_D_mul_M_le_six_mul_ell hℓ hD_sq hM_cube
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hemp]
  -- Piece A4: `Q^3 < p^k ≤ Q^ℓ` and `1 ≤ N k ≤ 2` ⇒ `A4.card ≤ 2 * (ℓ - 3) ≤ 2 * ℓ` ⇒ `∑ A4 ≤ 4 * ℓ`:
  have hA4 : ∑ k ∈ A4, N k ≤ 4 * ℓ := by
    have hcard : A4.card ≤ 2 * ℓ := by
      have h1 := multi_interval_pow_card_le (a := 3) (b := ℓ) hp (by omega) hQlt A4 (fun k hk => by
        have hkI := (Finset.mem_filter.mp hk).1
        have hlo := (Finset.mem_filter.mp hk).2.1
        have hpos := (Finset.mem_filter.mp hk).2.2.1
        exact ⟨hlo, hN_pos_ub k hkI (by omega)⟩)
      omega
    calc ∑ k ∈ A4, N k
        ≤ ∑ _k ∈ A4, 2 := Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2.2.2
      _ = A4.card * 2 := by simp [Finset.sum_const]
      _ ≤ (2 * ℓ) * 2 := Nat.mul_le_mul_right 2 hcard
      _ = 4 * ℓ := by ring
  omega

/-- **Step 3 (End-to-End `Theorem R28-1 Piece 3` Higher-Power Prime-Set Bound)**:
Given `p ≥ 2`, `Q ≥ 2`, `Q < p^2`, `ℓ ≥ 1`, `K : ℕ`, prime sets `S : ℕ → Finset ℕ` (`q ≤ Q`),
and multiplicative subgroups `H k : Finset (ZMod (p^k))` of size `≤ ℓ` containing `S k` such that
`(S k).Nonempty → p^k ≤ Q^ℓ` (which holds whenever `∀ q ∈ S k, p^k ∣ Φ_ℓ(q) < q^ℓ ≤ Q^ℓ`):
`∑ k ∈ Finset.Icc 2 K, (S k).card ≤ 14 * ℓ`! -/
theorem higher_power_prime_sets_sum_le_14_mul_ell {p Q ℓ K : ℕ}
    (hp : 2 ≤ p) (hQ : 2 ≤ Q) (hQlt : Q < p ^ 2) (hℓ : 1 ≤ ℓ)
    (S : ℕ → Finset ℕ)
    (H : ∀ k : ℕ, Finset (ZMod (p ^ k)))
    (hS_prime : ∀ k ∈ Finset.Icc 2 K, ∀ q ∈ S k, Nat.Prime q)
    (hS_le : ∀ k ∈ Finset.Icc 2 K, ∀ q ∈ S k, q ≤ Q)
    (hH_card : ∀ k ∈ Finset.Icc 2 K, (H k).card ≤ ℓ)
    (hH_one : ∀ k ∈ Finset.Icc 2 K, (1 : ZMod (p ^ k)) ∈ H k)
    (hH_mul : ∀ k ∈ Finset.Icc 2 K, ∀ x ∈ H k, ∀ y ∈ H k, x * y ∈ H k)
    (hH_sub : ∀ k ∈ Finset.Icc 2 K, ∀ q ∈ S k, (q : ZMod (p ^ k)) ∈ H k)
    (hS_ub : ∀ k ∈ Finset.Icc 2 K, (S k).Nonempty → p ^ k ≤ Q ^ ℓ) :
    ∑ k ∈ Finset.Icc 2 K, (S k).card ≤ 14 * ℓ := by
  refine higher_power_sum_le_14_mul_ell hp hQ hQlt hℓ (fun k => (S k).card) ?_ ?_ ?_
  · -- `N k ≤ ℓ` (since `Q < p^2 ≤ p^k`, so `d = 1` multiset pigeonhole gives `(S k).card ≤ ℓ`):
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hQ1 : Q ^ 1 < p ^ k := by
      have hpow : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
      simpa using lt_of_lt_of_le hQlt hpow
    have hch := multiset_pigeonhole_subgroup_cap (S k) (d := 1) le_rfl
      (hS_prime k hk) (hS_le k hk) hQ1 (H k) (hH_card k hk)
      (subgroup_contains_sym_prod (S k) (H k) (hH_one k hk) (hH_mul k hk) (hH_sub k hk))
    simpa [Nat.choose_one_right] using hch
  · intro k hk d hd hQd
    exact multiset_pigeonhole_subgroup_cap (S k) hd
      (hS_prime k hk) (hS_le k hk) hQd (H k) (hH_card k hk)
      (subgroup_contains_sym_prod (S k) (H k) (hH_one k hk) (hH_mul k hk) (hH_sub k hk))
  · intro k hk hpos
    exact hS_ub k hk (Finset.card_pos.mp hpos)

end OddPerfect.Paper.HigherPowerMultiset
