import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace OddPerfect.Paper.Wall2

/-! ## Section 1: Theorem R12-1 — Universal Factor-`D` Cut-Leakage Pigeonhole -/

/-- Window mass over `k` consecutive shells starting at `j0`. -/
def winMass (m : ℤ → ℚ) (k : ℕ) (j0 : ℤ) : ℚ := ∑ i ∈ Finset.range k, m (j0 + (i : ℤ))

/-- Boundary shell mass bounding upward jumps across `[j0, j0 + k)`. -/
def bdyMass (m : ℤ → ℚ) (k : ℕ) (j0 : ℤ) : ℚ := m (j0 - 1) + m (j0 + (k : ℤ) - 1)

private lemma sum_shift_eq {m : ℤ → ℚ} {J N d : ℕ}
    (hsupp : ∀ j : ℤ, ¬(0 ≤ j ∧ j < (J : ℤ)) → m j = 0) (hd : J + d ≤ N) :
    ∑ t ∈ Finset.range N, m ((t : ℤ) - (d : ℤ)) = ∑ j ∈ Finset.range J, m (j : ℤ) := by
  have h1 : ∑ t ∈ Finset.range N, m ((t : ℤ) - (d : ℤ)) =
      ∑ x ∈ (Finset.range N).image (fun t : ℕ => (t : ℤ) - (d : ℤ)), m x :=
    (Finset.sum_image fun x _ y _ hxy => by omega).symm
  have h2 : ∑ j ∈ Finset.range J, m (j : ℤ) =
      ∑ x ∈ (Finset.range J).image (fun j : ℕ => (j : ℤ)), m x :=
    (Finset.sum_image fun x _ y _ hxy => by omega).symm
  rw [h1, h2]; symm; apply Finset.sum_subset
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩; rw [Finset.mem_range] at hj
    exact Finset.mem_image.mpr ⟨j + d, Finset.mem_range.mpr (by omega), by omega⟩
  · intro x _ hx; apply hsupp; intro ⟨h0, hlt⟩
    exact hx (Finset.mem_image.mpr ⟨x.toNat, Finset.mem_range.mpr (by have := Int.toNat_of_nonneg h0; omega), Int.toNat_of_nonneg h0⟩)

/-- Exact double-sum window mass identity `∑ j0, winMass m k j0 = k * M_tot`. -/
theorem sum_winMass_eq (m : ℤ → ℚ) {J k : ℕ}
    (hsupp : ∀ j : ℤ, ¬(0 ≤ j ∧ j < (J : ℤ)) → m j = 0) :
    ∑ t ∈ Finset.range (J + k), winMass m k ((t : ℤ) - (k : ℤ) + 1) =
      (k : ℚ) * ∑ j ∈ Finset.range J, m (j : ℤ) := by
  unfold winMass; rw [Finset.sum_comm]
  have hterm : ∀ i ∈ Finset.range k,
      ∑ t ∈ Finset.range (J + k), m ((t : ℤ) - (k : ℤ) + 1 + (i : ℤ)) =
        ∑ j ∈ Finset.range J, m (j : ℤ) := by
    intro i hi; rw [Finset.mem_range] at hi
    simp_rw [show ∀ t : ℕ, (t : ℤ) - (k : ℤ) + 1 + (i : ℤ) = (t : ℤ) - ((k - 1 - i : ℕ) : ℤ)
      from fun _ => by omega]
    exact sum_shift_eq hsupp (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Exact double-sum boundary mass identity `∑ j0, bdyMass m k j0 = 2 * M_tot`. -/
theorem sum_bdyMass_eq (m : ℤ → ℚ) {J k : ℕ}
    (hsupp : ∀ j : ℤ, ¬(0 ≤ j ∧ j < (J : ℤ)) → m j = 0) :
    ∑ t ∈ Finset.range (J + k), bdyMass m k ((t : ℤ) - (k : ℤ) + 1) =
      2 * ∑ j ∈ Finset.range J, m (j : ℤ) := by
  unfold bdyMass; rw [Finset.sum_add_distrib]
  have h1 : ∑ t ∈ Finset.range (J + k), m ((t : ℤ) - (k : ℤ) + 1 - 1) = ∑ j ∈ Finset.range J, m (j : ℤ) := by
    simp_rw [show ∀ t : ℕ, (t : ℤ) - (k : ℤ) + 1 - 1 = (t : ℤ) - (k : ℤ) from fun _ => by omega]
    exact sum_shift_eq hsupp (by omega)
  have h2 : ∑ t ∈ Finset.range (J + k), m ((t : ℤ) - (k : ℤ) + 1 + (k : ℤ) - 1) = ∑ j ∈ Finset.range J, m (j : ℤ) := by
    simp_rw [show ∀ t : ℕ, (t : ℤ) - (k : ℤ) + 1 + (k : ℤ) - 1 = (t : ℤ) - ((0 : ℕ) : ℤ) from fun _ => by omega]
    exact sum_shift_eq hsupp (by omega)
  rw [h1, h2]; ring

/-- **Theorem R12-1**: Existence of `j0 ∈ (-k, J]` with `0 < winMass` and `k * leak ≤ 4 * winMass`. -/
theorem cut_leakage_pigeonhole (m leak : ℤ → ℚ) {J k : ℕ} (hk : 0 < k)
    (hnn : ∀ j, 0 ≤ m j) (hsupp : ∀ j : ℤ, ¬(0 ≤ j ∧ j < (J : ℤ)) → m j = 0)
    (hpos : 0 < ∑ j ∈ Finset.range J, m (j : ℤ))
    (hle : ∀ j0, leak j0 ≤ 2 * bdyMass m k j0) :
    ∃ j0 : ℤ, -(k : ℤ) < j0 ∧ j0 ≤ (J : ℤ) ∧
      0 < winMass m k j0 ∧ (k : ℚ) * leak j0 ≤ 4 * winMass m k j0 := by
  set W := Finset.range (J + k); let idx : ℕ → ℤ := fun t => (t : ℤ) - (k : ℤ) + 1
  have hsw : ∑ t ∈ W, winMass m k (idx t) = (k : ℚ) * ∑ j ∈ Finset.range J, m (j : ℤ) :=
    sum_winMass_eq m hsupp
  have hsb : ∑ t ∈ W, bdyMass m k (idx t) = 2 * ∑ j ∈ Finset.range J, m (j : ℤ) :=
    sum_bdyMass_eq m hsupp
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hsw_pos : 0 < ∑ t ∈ W, winMass m k (idx t) := by rw [hsw]; exact mul_pos hk_pos hpos
  by_contra hnone; push_neg at hnone
  have hnone' : ∀ t ∈ W, 0 < winMass m k (idx t) →
      4 * winMass m k (idx t) < (k : ℚ) * leak (idx t) := by
    intro t ht; rw [Finset.mem_range] at ht
    exact hnone (idx t) (by simp only [idx]; omega) (by simp only [idx]; omega)
  have hex : ∃ t1 ∈ W, 0 < winMass m k (idx t1) := by
    by_contra hall; push_neg at hall
    have hle0 : ∑ t ∈ W, winMass m k (idx t) ≤ 0 := by
      simpa using Finset.sum_le_sum (s := W) (f := fun t => winMass m k (idx t))
        (g := fun _ => (0 : ℚ)) hall
    linarith only [hsw_pos, hle0]
  rcases hex with ⟨t1, ht1W, ht1_pos⟩
  have hterm_le : ∀ t ∈ W, 4 * winMass m k (idx t) ≤ (k : ℚ) * (2 * bdyMass m k (idx t)) := by
    intro t ht; by_cases h0 : 0 < winMass m k (idx t)
    · have hmul := mul_le_mul_of_nonneg_left (hle (idx t)) hk_pos.le; linarith only [hnone' t ht h0, hmul]
    · have hzero : winMass m k (idx t) = 0 := le_antisymm (not_lt.mp h0) (Finset.sum_nonneg fun i _ => hnn _)
      have hbn : 0 ≤ bdyMass m k (idx t) := add_nonneg (hnn _) (hnn _)
      rw [hzero, mul_zero]; exact mul_nonneg hk_pos.le (mul_nonneg (by norm_num) hbn)
  have ht1_lt : 4 * winMass m k (idx t1) < (k : ℚ) * (2 * bdyMass m k (idx t1)) := by
    have hmul := mul_le_mul_of_nonneg_left (hle (idx t1)) hk_pos.le; linarith only [hnone' t1 ht1W ht1_pos, hmul]
  have hsum_lt := Finset.sum_lt_sum hterm_le ⟨t1, ht1W, ht1_lt⟩
  have hlhs : ∑ t ∈ W, (4 * winMass m k (idx t)) = 4 * (k : ℚ) * ∑ j ∈ Finset.range J, m (j : ℤ) := by
    rw [← Finset.mul_sum, hsw]; ring
  have hrhs : ∑ t ∈ W, ((k : ℚ) * (2 * bdyMass m k (idx t))) = 4 * (k : ℚ) * ∑ j ∈ Finset.range J, m (j : ℤ) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsb]; ring
  rw [hlhs, hrhs] at hsum_lt; exact lt_irrefl _ hsum_lt

/-! ## Section 2: Theorem R10-1 — Dual Local-Min Law & Interior Forest-Kill -/

private lemma geom_sum_mul_pred (v a : ℕ) (hv : 1 ≤ v) :
    (v - 1) * ∑ i ∈ Finset.range (a + 1), v ^ i + 1 = v ^ (a + 1) := by
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep : (v - 1) * v ^ (a + 1) + v ^ (a + 1) = v ^ (a + 1 + 1) := by
      have h1 := (add_mul (v - 1) 1 (v ^ (a + 1))).symm
      rw [one_mul, Nat.sub_add_cancel hv] at h1; rw [h1, ← pow_succ']
    omega

private lemma add_two_pow_ge (v a : ℕ) (ha : 2 ≤ a) :
    v ^ a + 2 * a * v ^ (a - 1) ≤ (v + 2) ^ a := by
  induction a with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have hmul := Nat.mul_le_mul_left (v + 2) (ih hn); rw [← pow_succ'] at hmul
      have hv_eq : v * v ^ (n - 1) = v ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      calc v ^ (n + 1) + 2 * (n + 1) * v ^ n
          = v * v ^ n + 2 * v ^ n + 2 * n * (v * v ^ (n - 1)) := by rw [hv_eq, pow_succ']; ring
        _ ≤ v * v ^ n + 2 * v ^ n + 2 * n * (v * v ^ (n - 1)) + 4 * n * v ^ (n - 1) :=
            Nat.le_add_right _ _
        _ = (v + 2) * (v ^ n + 2 * n * v ^ (n - 1)) := by ring
        _ ≤ (v + 2) ^ (n + 1) := hmul
    · have hn1 : n = 1 := by omega
      subst hn1
      have h1 : (1 : ℕ) + 1 = 2 := rfl
      have h2 : (1 : ℕ) + 1 - 1 = 1 := rfl
      rw [h1, h2, pow_one]
      nlinarith

/-- **Theorem R10-1A**: For every `v ≥ 3` and `a ≥ 2`, `∑_{i=0}^a v^i < (v + 2)^a`. -/
theorem dual_local_min_law {v a : ℕ} (hv : 3 ≤ v) (ha : 2 ≤ a) :
    ∑ i ∈ Finset.range (a + 1), v ^ i < (v + 2) ^ a := by
  have h1 := geom_sum_mul_pred v a (by omega); have h2 := add_two_pow_ge v a ha
  have h4 : v ^ a + 4 * v ^ (a - 1) ≤ (v + 2) ^ a := by
    have := Nat.mul_le_mul_right (v ^ (a - 1)) (by omega : 4 ≤ 2 * a); omega
  have hpow : v * v ^ (a - 1) = v ^ a := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hpow_pos : 1 ≤ v ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
  have hlt : (v - 1) * ∑ i ∈ Finset.range (a + 1), v ^ i < (v - 1) * (v + 2) ^ a := by
    have hmul := Nat.mul_le_mul_left (v - 1) h4
    have hsub : (v - 1) * (v ^ a + 4 * v ^ (a - 1)) + (v ^ a + 4 * v ^ (a - 1)) =
        v ^ (a + 1) + 4 * v ^ a := by
      have ha1 := (add_mul (v - 1) 1 (v ^ a + 4 * v ^ (a - 1))).symm
      rw [one_mul, Nat.sub_add_cancel (by omega : 1 ≤ v)] at ha1
      rw [ha1, mul_add, ← pow_succ', mul_left_comm, hpow]
    have hv3 : 3 * v ^ (a - 1) ≤ v ^ a := by rw [← hpow]; exact Nat.mul_le_mul_right _ hv
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **Theorem R10-1B**: Exact cycle-rank vertex bound in terms of `β₁` and `bT`. -/
theorem cycle_rank_vertex_bound {M n2 n4 E bT sumDeg β₁ : ℕ}
    (hhand : sumDeg = 2 * E + bT) (hdeg_lb : 2 * n2 + 4 * n4 ≤ sumDeg)
    (hindep : 2 * n2 ≤ 2 * M * n4 + bT) (hbeta : E + 1 = n2 + n4 + β₁) :
    2 * n4 + 2 ≤ 2 * β₁ + bT ∧
      2 * (n2 + n4) + 2 * (M + 1) ≤ 2 * (M + 1) * β₁ + (M + 2) * bT := by
  have hn4 : 2 * n4 + 2 ≤ 2 * β₁ + bT := by omega
  refine ⟨hn4, ?_⟩; have hmul := Nat.mul_le_mul_left (M + 1) hn4
  have h1 : 2 * M * n4 + bT + 2 * n4 + 2 * (M + 1) = (M + 1) * (2 * n4 + 2) + bT := by ring
  have h2 : (M + 1) * (2 * β₁ + bT) + bT = 2 * (M + 1) * β₁ + (M + 2) * bT := by ring
  omega

/-- **Theorem R10-1C**: Complete unconditional interior forest-kill `|T| + M + 1 ≤ (M+2)*bT/2`. -/
theorem forest_vertex_bound {M n2 n4 E bT sumDeg : ℕ}
    (hhand : sumDeg = 2 * E + bT) (hdeg_lb : 2 * n2 + 4 * n4 ≤ sumDeg)
    (hindep : 2 * n2 ≤ 2 * M * n4 + bT) (hforest : E + 1 ≤ n2 + n4) :
    n2 + n4 + (M + 1) ≤ ((M + 2) * bT) / 2 := by
  have hn4 : 2 * n4 + 2 ≤ bT := by omega
  have hmul := Nat.mul_le_mul_left (M + 1) hn4
  have h1 : 2 * M * n4 + bT + 2 * n4 + 2 * (M + 1) = (M + 1) * (2 * n4 + 2) + bT := by ring
  have h2 : (M + 1) * bT + bT = (M + 2) * bT := by ring
  omega

def lnLB (x : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, (2 : ℚ) / (2 * (k : ℚ) + 1) * ((x - 1) / (x + 1)) ^ (2 * k + 1)

def lnUB (x : ℚ) (N : ℕ) : ℚ :=
  lnLB x N + (2 : ℚ) / (2 * (N : ℚ) + 1) * ((x - 1) / (x + 1)) ^ (2 * N + 1) /
    (1 - ((x - 1) / (x + 1)) ^ 2)

/-- **Theorem R13-1**: Exact rational certification `I_Tier1 > 704/1000 > 694/1000 > ln 2`. -/
theorem compact_2tier_abundancy_gt_log2 :
    (704 : ℚ) / 1000 < lnLB (3 / 2) 4 - (1 / 3 : ℚ) +
        (1 / 3 : ℚ) * (2 * lnLB 2 5 + lnLB (5 / 3) 4) ∧
      lnUB 2 5 < (694 : ℚ) / 1000 ∧
      (4 : ℚ) / 10 < lnLB (3 / 2) 4 ∧ (15 : ℚ) / 100 < lnLB (7 / 6) 3 := by
  unfold lnUB lnLB; norm_num [Finset.sum_range_succ, Finset.sum_range_zero]

/-- **Theorem R14-1**: Parseval–Kakeya collapse `m^2 ≤ ℓ₁ → (C * ℓ₁ * L / m) / m ≥ C * L`. -/
theorem parseval_kakeya_collapse {m ℓ₁ C L : ℚ}
    (hm : 0 < m) (hC : 0 < C) (hL : 0 < L) (hP : m ^ 2 ≤ ℓ₁) :
    (1 : ℚ) ≤ ℓ₁ / m ^ 2 ∧ C * L ≤ (C * ℓ₁ * L / m) / m := by
  have h1 : (1 : ℚ) ≤ ℓ₁ / m ^ 2 := (one_le_div (pow_pos hm 2)).mpr hP
  refine ⟨h1, ?_⟩
  have hrew : (C * ℓ₁ * L / m) / m = (C * L) * (ℓ₁ / m ^ 2) := by rw [div_div, ← sq]; ring
  rw [hrew]; have hCL : 0 ≤ C * L := mul_nonneg hC.le hL.le; nlinarith only [h1, hCL]

/-! ## Section 4: Theorem R7-1 — Exact Complete-Period Subgroup-Progression Count over `ZMod q` -/

private lemma affine_eq_of_le {q step a i j : ℕ} (hcop : Nat.Coprime step q)
    (hle : i ≤ j) (hlt : j - i < q) (hmod : (a + step * i) % q = (a + step * j) % q) : i = j := by
  have hxy : a + step * i ≤ a + step * j := Nat.add_le_add_left (Nat.mul_le_mul_left step hle) a
  have hx := Nat.div_add_mod (a + step * i) q; have hy := Nat.div_add_mod (a + step * j) q
  have hdiv : (a + step * i) / q ≤ (a + step * j) / q := Nat.div_le_div_right hxy
  have hqm : q * ((a + step * j) / q - (a + step * i) / q) + q * ((a + step * i) / q) =
      q * ((a + step * j) / q) := by rw [← mul_add, Nat.sub_add_cancel hdiv]
  have hsm : step * (j - i) + step * i = step * j := by rw [← mul_add, Nat.sub_add_cancel hle]
  have hdvd : q ∣ step * (j - i) := ⟨(a + step * j) / q - (a + step * i) / q, by omega⟩
  have hzero := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hdvd) hlt
  omega

private lemma affine_injOn_Ico {q step : ℕ} (hcop : Nat.Coprime step q) (a offset : ℕ) :
    Set.InjOn (fun i : ℕ => ((a + step * i : ℕ) : ZMod q))
      (Finset.Ico offset (offset + q) : Set ℕ) := by
  intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
  have hmod := (ZMod.natCast_eq_natCast_iff' (a + step * i) (a + step * j) q).mp hij
  rcases le_total i j with hle | hle
  · exact affine_eq_of_le hcop hle (by omega) hmod
  · exact (affine_eq_of_le hcop hle (by omega) hmod.symm).symm

/-- **Theorem R7-1**: Complete period `[offset, offset+q)` hits `H : Finset (ZMod q)` `H.card` times. -/
theorem complete_period_coset_count {q : ℕ} [NeZero q] {step : ℕ} (hcop : Nat.Coprime step q)
    (a offset : ℕ) (H : Finset (ZMod q)) :
    ((Finset.Ico offset (offset + q)).filter
      (fun i => ((a + step * i : ℕ) : ZMod q) ∈ H)).card = H.card := by
  set I := Finset.Ico offset (offset + q); set f : ℕ → ZMod q := fun i => ((a + step * i : ℕ) : ZMod q)
  have hinj : Set.InjOn f (I : Set ℕ) := affine_injOn_Ico hcop a offset
  have hI_card : (I.image f).card = q := by rw [Finset.card_image_of_injOn hinj]; simp [I]
  have himg_univ : I.image f = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (le_of_eq (by rw [Finset.card_univ, ZMod.card, hI_card]))
  have hfilt_img : (I.filter (fun i => f i ∈ H)).image f = H := by
    ext x; constructor
    · intro hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    · intro hxH; have hxU : x ∈ I.image f := by rw [himg_univ]; exact Finset.mem_univ x
      rcases Finset.mem_image.mp hxU with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hxH⟩, rfl⟩
  have hinj_filt : Set.InjOn f ((I.filter (fun i => f i ∈ H)) : Set ℕ) :=
    hinj.mono fun i hi => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
  calc (I.filter (fun i => f i ∈ H)).card
      = ((I.filter (fun i => f i ∈ H)).image f).card := (Finset.card_image_of_injOn hinj_filt).symm
    _ = H.card := by rw [hfilt_img]

/-- **Corollary R7-1B**: Across `Q_per` periods `[0, Q_per * q)`, exact hit count is `Q_per * H.card`. -/
theorem complete_period_blocks_count {q : ℕ} [NeZero q] {step : ℕ} (hcop : Nat.Coprime step q)
    (a Q_per : ℕ) (H : Finset (ZMod q)) :
    ((Finset.range (Q_per * q)).filter
      (fun i => ((a + step * i : ℕ) : ZMod q) ∈ H)).card = Q_per * H.card := by
  induction Q_per with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.range ((n + 1) * q) = Finset.range (n * q) ∪ Finset.Ico (n * q) (n * q + q) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have hmul : (n + 1) * q = n * q + q := by ring
      omega
    have hdisj : Disjoint (Finset.range (n * q)) (Finset.Ico (n * q) (n * q + q)) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, complete_period_coset_count hcop a (n * q) H]; ring

end OddPerfect.Paper.Wall2
