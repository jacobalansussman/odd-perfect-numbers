import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
open Polynomial

namespace OddPerfect.Paper.Model3ADivVieta

/-- Helper: sum of `2 * k` odd natural numbers is even. -/
private lemma sum_odd_even_card {S : Finset ℕ} {k : ℕ}
    (hcard : S.card = 2 * k) (hodd : ∀ p ∈ S, p % 2 = 1) :
    (∑ p ∈ S, p) % 2 = 0 := by
  have hmod : (∑ p ∈ S, p) % 2 = (∑ p ∈ S, (p % 2)) % 2 := by
    rw [Finset.sum_nat_mod]
  rw [hmod]
  have hsum1 : ∑ p ∈ S, (p % 2) = S.card := by
    rw [Finset.sum_congr rfl fun p hp => hodd p hp]
    simp
  rw [hsum1, hcard]
  omega

/-- Helper: the polynomial `P(X) = ∑_{i=0}^{2k} X^i` over a field `F` is monic of degree `2k`
with coefficient of `X^(2k - 1)` equal to `1`. -/
private lemma geomPoly_props {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k) :
    let P : F[X] := ∑ i ∈ Finset.range (2 * k + 1), Polynomial.X ^ i
    P.natDegree = 2 * k ∧ P.Monic ∧ P.coeff (2 * k - 1) = 1 := by
  intro P
  have hcoeff : ∀ n, P.coeff n = if n < 2 * k + 1 then (1 : F) else 0 := by
    intro n
    have hsum : P.coeff n = ∑ i ∈ Finset.range (2 * k + 1), (Polynomial.X ^ i : F[X]).coeff n := by
      simpa [P] using (map_sum (Polynomial.lcoeff F n) (fun i => (Polynomial.X ^ i : F[X])) (Finset.range (2 * k + 1)))
    rw [hsum]
    by_cases hn : n < 2 * k + 1
    · rw [if_pos hn, Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; rw [Polynomial.coeff_X_pow, if_neg (Ne.symm hbn)]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [if_neg hn, Finset.sum_eq_zero]
      intro b hb
      have hlt : b < 2 * k + 1 := Finset.mem_range.mp hb
      rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  have hdeg_le : P.natDegree ≤ 2 * k := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [hcoeff n, if_neg (by omega)]
  have hlead_ne : P.coeff (2 * k) ≠ 0 := by
    rw [hcoeff (2 * k), if_pos (by omega)]; exact one_ne_zero
  have hdeg : P.natDegree = 2 * k := le_antisymm hdeg_le (le_natDegree_of_ne_zero hlead_ne)
  have hmon : P.Monic := by
    rw [Monic, leadingCoeff, hdeg, hcoeff (2 * k), if_pos (by omega)]
  have hnext : P.coeff (2 * k - 1) = 1 := by
    rw [hcoeff (2 * k - 1), if_pos (by omega)]
  exact ⟨hdeg, hmon, hnext⟩

/-- Helper: for any monic polynomial `P = ∏_{r ∈ R} (X - C r)` of degree `n ≥ 1`,
`P.coeff (n - 1) = - ∑ r ∈ R, r`. -/
private lemma prod_X_sub_C_coeff_pred {F : Type*} [Field F] [DecidableEq F]
    (R : Finset F) (hpos : 1 ≤ R.card) :
    (∏ r ∈ R, (Polynomial.X - C r)).coeff (R.card - 1) = - ∑ r ∈ R, r := by
  induction R using Finset.induction_on with
  | empty => simp at hpos
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · have hs1 : 1 ≤ s.card := Finset.one_le_card.mpr hs
      have hmon_s : (∏ r ∈ s, (Polynomial.X - C r)).Monic :=
        monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r
      have hdeg_s : (∏ r ∈ s, (Polynomial.X - C r)).natDegree = s.card := by
        rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C r]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      have hlead_s : (∏ r ∈ s, (Polynomial.X - C r)).coeff s.card = 1 := by
        rw [← hdeg_s]; exact hmon_s.leadingCoeff
      have hsub_eq : s.card + 1 - 1 = s.card := by omega
      have hcard_pred : s.card - 1 + 1 = s.card := by omega
      have hcoeff_X : (Polynomial.X * ∏ r ∈ s, (Polynomial.X - C r)).coeff s.card =
          (∏ r ∈ s, (Polynomial.X - C r)).coeff (s.card - 1) := by
        conv_lhs => rw [← hcard_pred]
        exact coeff_X_mul _ _
      rw [hsub_eq, sub_mul, coeff_sub, hcoeff_X, coeff_C_mul, ih hs1, hlead_s]; ring

/-- **Theorem 1 (`B-MODEL3A-VIETA-PARITY` — Unconditional Vieta-Parity In-Degree Cap)**:
For ANY odd prime `q`, ANY `k ≥ 1` (prime OR composite `2k + 1`!), ANY `[L, L + Δ]` with
`2 * k + 1 < L`, `2 * k * Δ + 1 < L`, `L ≤ q ≤ L + Δ`, and ANY Finset `S` of odd primes in
`[L, L + Δ]` dividing `q ∣ ∑_{i=0}^{2k} p^i`, we have **`S.card ≤ 2 * k - 1`**! -/
theorem vieta_parity_in_degree_cap
    {q k L Δ : ℕ} {S : Finset ℕ}
    (hq : Nat.Prime q) (hk : 1 ≤ k)
    (hL_gt : 2 * k + 1 < L)
    (hDelta : 2 * k * Δ + 1 < L)
    (hq_lo : L ≤ q) (hq_hi : q ≤ L + Δ)
    (hS_odd : ∀ p ∈ S, p % 2 = 1)
    (hS_lo : ∀ p ∈ S, L ≤ p) (hS_hi : ∀ p ∈ S, p ≤ L + Δ)
    (hS_dvd : ∀ p ∈ S, q ∣ ∑ i ∈ Finset.range (2 * k + 1), p ^ i) :
    S.card ≤ 2 * k - 1 := by
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  set P : (ZMod q)[X] := ∑ i ∈ Finset.range (2 * k + 1), Polynomial.X ^ i
  obtain ⟨hdeg, hmon, hnext⟩ := geomPoly_props (F := ZMod q) hk
  change P.natDegree = 2 * k at hdeg
  change P.Monic at hmon
  change P.coeff (2 * k - 1) = 1 at hnext
  have hΔL : Δ < L := by
    have : Δ ≤ 2 * k * Δ := Nat.le_mul_of_pos_left Δ (by omega)
    omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod q) S := by
    intro a ha b hb hab
    have ha1 := hS_lo a ha; have ha2 := hS_hi a ha
    have hb1 := hS_lo b hb; have hb2 := hS_hi b hb
    have hΔq : Δ < q := by omega
    rcases le_total a b with hle | hle
    · have hdvd : q ∣ (b - a) := by
        have h0 : ((b - a : ℕ) : ZMod q) = 0 := by
          rw [Nat.cast_sub hle]; exact sub_eq_zero.mpr hab.symm
        exact (ZMod.natCast_eq_zero_iff _ q).mp h0
      have hba : b - a ≤ Δ := by omega
      have h0 : b - a = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      omega
    · have hdvd : q ∣ (a - b) := by
        have h0 : ((a - b : ℕ) : ZMod q) = 0 := by
          rw [Nat.cast_sub hle]; exact sub_eq_zero.mpr hab
        exact (ZMod.natCast_eq_zero_iff _ q).mp h0
      have hab' : a - b ≤ Δ := by omega
      have h0 : a - b = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      omega
  set R : Finset (ZMod q) := S.image (Nat.cast : ℕ → ZMod q)
  have hR_card : R.card = S.card := Finset.card_image_of_injOn hinj
  have hR_sub_roots : R.val ≤ P.roots := by
    rw [Multiset.le_iff_subset R.nodup]
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    rw [mem_roots hmon.ne_zero, IsRoot.def]
    have hev : P.eval (p : ZMod q) = ((∑ i ∈ Finset.range (2 * k + 1), p ^ i : ℕ) : ZMod q) := by
      have h1 := map_sum (Polynomial.evalRingHom (p : ZMod q))
        (fun i => (Polynomial.X ^ i : (ZMod q)[X])) (Finset.range (2 * k + 1))
      simpa [P] using h1
    rw [hev]
    exact (ZMod.natCast_eq_zero_iff _ q).mpr (hS_dvd p hp)
  have hcard_le : S.card ≤ 2 * k := by
    have h1 : R.card ≤ P.roots.card := Multiset.card_le_card hR_sub_roots
    have h2 : P.roots.card ≤ P.natDegree := card_roots' P
    omega
  by_contra hgt
  have hcard_eq : S.card = 2 * k := by omega
  have hroots_eq : R.val = P.roots := by
    refine Multiset.eq_of_le_of_card_le hR_sub_roots ?_
    have h2 : P.roots.card ≤ P.natDegree := card_roots' P
    change P.roots.card ≤ R.card
    omega
  have hP_eq : P = ∏ r ∈ R, (Polynomial.X - C r) := by
    have hcard_r : P.roots.card = P.natDegree := by
      rw [← hroots_eq]; change R.card = P.natDegree; omega
    have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard_r
    rw [← hroots_eq] at hprod
    exact hprod.symm
  have hcoeff_eq : (1 : ZMod q) = - ∑ r ∈ R, r := by
    have h1 := prod_X_sub_C_coeff_pred R (by omega)
    rw [hR_card, hcard_eq] at h1
    rw [← hP_eq, hnext] at h1
    exact h1
  have hsum_R : ∑ r ∈ R, r = ((∑ p ∈ S, p : ℕ) : ZMod q) := by
    rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    push_cast; rfl
  have hsum_zero : (((∑ p ∈ S, p) + 1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, ← hsum_R]; linear_combination hcoeff_eq
  have hdvd_sum : q ∣ (∑ p ∈ S, p) + 1 := (ZMod.natCast_eq_zero_iff _ q).mp hsum_zero
  rcases hdvd_sum with ⟨m, hm⟩
  have hsum_lo : 2 * k * L ≤ ∑ p ∈ S, p := by
    have := Finset.card_nsmul_le_sum S (fun p => p) L (fun p hp => hS_lo p hp)
    simpa [hcard_eq] using this
  have hsum_hi : ∑ p ∈ S, p ≤ 2 * k * (L + Δ) := by
    have := Finset.sum_le_card_nsmul S (fun p => p) (L + Δ) (fun p hp => hS_hi p hp)
    simpa [hcard_eq] using this
  have hm_gt : 2 * k - 1 < m := by
    by_contra hle
    have hm1 : m ≤ 2 * k - 1 := by omega
    have h1 : q * m ≤ (L + Δ) * (2 * k - 1) := Nat.mul_le_mul hq_hi hm1
    have h2 : (L + Δ) * (2 * k - 1) < 2 * k * L + 1 := by
      have : (2 * k - 1) * Δ ≤ 2 * k * Δ := Nat.mul_le_mul_right Δ (by omega)
      have : (L + Δ) * (2 * k - 1) = (2 * k - 1) * L + (2 * k - 1) * Δ := by ring
      have : 2 * k * L = (2 * k - 1) * L + L := by
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, add_mul, one_mul]
      omega
    omega
  have hm_lt : m < 2 * k + 1 := by
    by_contra hge
    have hm1 : 2 * k + 1 ≤ m := by omega
    have h1 : L * (2 * k + 1) ≤ q * m := Nat.mul_le_mul hq_lo hm1
    have h2 : 2 * k * (L + Δ) + 1 < L * (2 * k + 1) := by
      have : 2 * k * (L + Δ) = 2 * k * L + 2 * k * Δ := by ring
      have : L * (2 * k + 1) = 2 * k * L + L := by ring
      omega
    omega
  have hm_eq : m = 2 * k := by omega
  rw [hm_eq] at hm
  have heven := sum_odd_even_card hcard_eq hS_odd
  have h2dvd : (q * (2 * k)) % 2 = 0 := by
    have : q * (2 * k) = 2 * (q * k) := by ring
    omega
  omega

/-- **Theorem 2 (`Divisibility-Drop` Core with Patched `rad(a' + 1) ∣ (a + 1)`)**:
If `v` is a prime dividing `∑_{i ≤ a'} u^i` with `a' + 1 < v` and `u % v ≠ 1` (automatic when
`u ∈ [X, X + Δ]` and `v ∈ [X, X + Δ]` with `Δ < X` and `u ≠ v`), and every prime `ℓ ∣ (a' + 1)`
also divides `a + 1`, then there exists a prime `ℓ ≤ a' + 1` dividing `∑_{i ≤ a} v^i`! -/
theorem divisibility_drop_rad
    {u v a a' : ℕ} (hv : Nat.Prime v) (ha'_pos : 1 ≤ a')
    (hv_gt : a' + 1 < v) (huv_ne : u % v ≠ 1)
    (hdvd : v ∣ ∑ i ∈ Finset.range (a' + 1), u ^ i)
    (hrad : ∀ ℓ, Nat.Prime ℓ → ℓ ∣ (a' + 1) → ℓ ∣ (a + 1)) :
    ∃ ℓ, Nat.Prime ℓ ∧ ℓ ≤ a' + 1 ∧ ℓ ∣ ∑ i ∈ Finset.range (a + 1), v ^ i := by
  haveI : Fact (Nat.Prime v) := ⟨hv⟩
  -- In `(ZMod v)ˣ`, `u` has order `d > 1` dividing `a' + 1` and `v - 1`:
  have hu_pow : (u : ZMod v) ^ (a' + 1) = 1 := by
    have hgeom : (u : ZMod v) ^ (a' + 1) - 1 =
        ((u : ZMod v) - 1) * ∑ i ∈ Finset.range (a' + 1), (u : ZMod v) ^ i := by
      have := geom_sum_mul (u : ZMod v) (a' + 1)
      linear_combination this.symm
    have hsum0 : ∑ i ∈ Finset.range (a' + 1), (u : ZMod v) ^ i = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ v).mpr hdvd
      simpa using h0
    rw [hsum0, mul_zero] at hgeom
    exact sub_eq_zero.mp hgeom
  have hu_ne1 : (u : ZMod v) ≠ 1 := by
    intro h1
    have hmod : u % v = 1 % v := (ZMod.natCast_eq_natCast_iff' u 1 v).mp (by simpa using h1)
    rw [Nat.mod_eq_of_lt hv.one_lt] at hmod
    exact huv_ne hmod
  have hu_ne0 : (u : ZMod v) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hu_pow; exact zero_ne_one hu_pow
  set d := orderOf (u : ZMod v)
  have hd_dvd_a' : d ∣ a' + 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hd_ne1 : d ≠ 1 := by
    intro h1; exact hu_ne1 (orderOf_eq_one_iff.mp h1)
  have hd_ne0 : d ≠ 0 := ne_of_gt (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨a' + 1, by omega, hu_pow⟩))
  obtain ⟨ℓ, hℓp, hℓd⟩ := Nat.exists_prime_and_dvd hd_ne1
  have hℓa' : ℓ ∣ a' + 1 := dvd_trans hℓd hd_dvd_a'
  have hℓa : ℓ ∣ a + 1 := hrad ℓ hℓp hℓa'
  have hℓ_le : ℓ ≤ a' + 1 := Nat.le_of_dvd (by omega) hℓa'
  -- Also `d ∣ v - 1` by Fermat's little theorem in `ZMod v`:
  have hu_flt : (u : ZMod v) ^ (v - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu_ne0
  have hℓv1 : ℓ ∣ v - 1 := dvd_trans hℓd (orderOf_dvd_of_pow_eq_one hu_flt)
  -- Since `v ≡ 1 (mod ℓ)`, `∑_{i ≤ a} v^i ≡ a + 1 ≡ 0 (mod ℓ)`!
  have hv1 : (v : ZMod ℓ) = 1 := by
    have h0 : ((v - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hℓv1
    have h1 : 1 ≤ v := by omega
    rw [Nat.cast_sub h1] at h0
    exact sub_eq_zero.mp (by simpa using h0)
  have hsum_dvd : ℓ ∣ ∑ i ∈ Finset.range (a + 1), v ^ i := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp only [hv1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_zero_iff (a + 1) ℓ).mpr hℓa
  exact ⟨ℓ, hℓp, hℓ_le, hsum_dvd⟩

/-- **Theorem 3 (Exact Coeff-1 Farkas LP Dual Leakage Floors for `{2k}`, `{2,4}`, `{2,4,6}`, `{2,4,6,10}`)**:
Pure-`ℚ` verification of all four `#173`-audited coeff-1 Farkas LP dual proofs, showing that
total leakage `Q_in + Q_out` MUST be a positive constant fraction of `|V|` on flat simple shells
for every pure `{2k}` (`≥ 1`) and mixed `{2,4}` (`≥ 2/3`), `{2,4,6}` (`≥ 1/6`), `{2,4,6,10}` (`≥ 3/118`)! -/
theorem farkas_leakage_floor_pure_2k
    {k x0 xp qin qout : ℚ} (hk : 1 ≤ k)
    (hx0 : 0 ≤ x0) (hxp : 0 ≤ xp)
    (hqin : 2 * k * x0 ≤ qin)
    (hqout : xp ≤ qout) :
    x0 + xp ≤ qin + qout := by
  nlinarith

theorem farkas_leakage_floor_24
    {x20 x2p x40 x4p f22 f24 f42 f44 qin2 qin4 qout2 qout4 : ℚ}
    (hx20 : 0 ≤ x20) (hx2p : 0 ≤ x2p) (hx40 : 0 ≤ x40) (hx4p : 0 ≤ x4p)
    (hf22 : 0 ≤ f22) (hf24 : 0 ≤ f24) (hf42 : 0 ≤ f42) (hf44 : 0 ≤ f44)
    (hqin2 : 0 ≤ qin2) (hqin4 : 0 ≤ qin4) (hqout2 : 0 ≤ qout2) (hqout4 : 0 ≤ qout4)
    -- Row balance & divisibility drop:
    (hrow2 : f22 + f24 + qout2 = 2 * (x20 + x2p))
    (hrow4 : f42 + f44 + qout4 = 4 * (x40 + x4p))
    (hdrop2 : x2p ≤ qout2) (hdrop4 : x4p ≤ qout4)
    (hself2 : f22 ≤ x2p) (hself4 : f44 ≤ 3 * x4p)
    -- Vieta-parity in-degree caps:
    (hv2 : f22 + f24 ≤ x2p + x40 + x4p)
    (hv4 : f42 + f44 ≤ 3 * (x20 + x2p + x4p))
    -- Column balance:
    (hcol2 : f22 + f42 + qin2 = 2 * (x20 + x2p))
    (hcol4 : f24 + f44 + qin4 = 4 * (x40 + x4p)) :
    (2 / 3 : ℚ) * (x20 + x2p + x40 + x4p) ≤ qin2 + qin4 + qout2 + qout4 := by
  -- Coeff-1 Farkas dual: (1/3) * (row4 - col4 + ...) + ...; `linarith` certifies instantly!
  linarith

theorem farkas_leakage_floor_246
    {x20 x2p x40 x4p x60 x6p
     f22 f24 f26 f42 f44 f46 f62 f64 f66
     qin2 qin4 qin6 qout2 qout4 qout6 : ℚ}
    (hx20 : 0 ≤ x20) (hx2p : 0 ≤ x2p) (hx40 : 0 ≤ x40) (hx4p : 0 ≤ x4p) (hx60 : 0 ≤ x60) (hx6p : 0 ≤ x6p)
    (hf22 : 0 ≤ f22) (hf24 : 0 ≤ f24) (hf26 : 0 ≤ f26)
    (hf42 : 0 ≤ f42) (hf44 : 0 ≤ f44) (hf46 : 0 ≤ f46)
    (hf62 : 0 ≤ f62) (hf64 : 0 ≤ f64) (hf66 : 0 ≤ f66)
    (hqin2 : 0 ≤ qin2) (hqin4 : 0 ≤ qin4) (hqin6 : 0 ≤ qin6)
    (hqout2 : 0 ≤ qout2) (hqout4 : 0 ≤ qout4) (hqout6 : 0 ≤ qout6)
    (hrow2 : f22 + f24 + f26 + qout2 = 2 * (x20 + x2p))
    (hrow4 : f42 + f44 + f46 + qout4 = 4 * (x40 + x4p))
    (hrow6 : f62 + f64 + f66 + qout6 = 6 * (x60 + x6p))
    (hdrop2 : x2p ≤ qout2) (hdrop4 : x4p ≤ qout4) (hdrop6 : x6p ≤ qout6)
    (hself2 : f22 ≤ x2p) (hself4 : f44 ≤ 3 * x4p) (hself6 : f66 ≤ 5 * x6p)
    -- Per-class Vieta-parity caps (each `q ∈ V_b` receives `≤ a - 1` arrows from `V_a`):
    (hv24 : f24 ≤ x40 + x4p) (hv26 : f26 ≤ x60 + x6p)
    (hv42 : f42 ≤ 3 * (x20 + x2p)) (hv46 : f46 ≤ 3 * (x60 + x6p))
    (hv62 : f62 ≤ 5 * (x20 + x2p)) (hv64 : f64 ≤ 5 * (x40 + x4p))
    (hcol2 : f22 + f42 + f62 + qin2 = 2 * (x20 + x2p))
    (hcol4 : f24 + f44 + f64 + qin4 = 4 * (x40 + x4p))
    (hcol6 : f26 + f46 + f66 + qin6 = 6 * (x60 + x6p)) :
    (1 / 6 : ℚ) * (x20 + x2p + x40 + x4p + x60 + x6p) ≤
      qin2 + qin4 + qin6 + qout2 + qout4 + qout6 := by
  linarith

theorem farkas_leakage_floor_24610
    {x20 x2p x40 x4p x60 x6p x100 x10p
     f22 f24 f26 f210 f42 f44 f46 f410 f62 f64 f66 f610 f102 f104 f106 f1010
     qin2 qin4 qin6 qin10 qout2 qout4 qout6 qout10 : ℚ}
    (hx20 : 0 ≤ x20) (hx2p : 0 ≤ x2p) (hx40 : 0 ≤ x40) (hx4p : 0 ≤ x4p)
    (hx60 : 0 ≤ x60) (hx6p : 0 ≤ x6p) (hx100 : 0 ≤ x100) (hx10p : 0 ≤ x10p)
    (hf22 : 0 ≤ f22) (hf24 : 0 ≤ f24) (hf26 : 0 ≤ f26) (hf210 : 0 ≤ f210)
    (hf42 : 0 ≤ f42) (hf44 : 0 ≤ f44) (hf46 : 0 ≤ f46) (hf410 : 0 ≤ f410)
    (hf62 : 0 ≤ f62) (hf64 : 0 ≤ f64) (hf66 : 0 ≤ f66) (hf610 : 0 ≤ f610)
    (hf102 : 0 ≤ f102) (hf104 : 0 ≤ f104) (hf106 : 0 ≤ f106) (hf1010 : 0 ≤ f1010)
    (hqin2 : 0 ≤ qin2) (hqin4 : 0 ≤ qin4) (hqin6 : 0 ≤ qin6) (hqin10 : 0 ≤ qin10)
    (hqout2 : 0 ≤ qout2) (hqout4 : 0 ≤ qout4) (hqout6 : 0 ≤ qout6) (hqout10 : 0 ≤ qout10)
    (hrow2 : f22 + f24 + f26 + f210 + qout2 = 2 * (x20 + x2p))
    (hrow4 : f42 + f44 + f46 + f410 + qout4 = 4 * (x40 + x4p))
    (hrow6 : f62 + f64 + f66 + f610 + qout6 = 6 * (x60 + x6p))
    (hrow10 : f102 + f104 + f106 + f1010 + qout10 = 10 * (x100 + x10p))
    (hdrop2 : x2p ≤ qout2) (hdrop4 : x4p ≤ qout4) (hdrop6 : x6p ≤ qout6) (hdrop10 : x10p ≤ qout10)
    (hself2 : f22 ≤ x2p) (hself4 : f44 ≤ 3 * x4p) (hself6 : f66 ≤ 5 * x6p) (hself10 : f1010 ≤ 9 * x10p)
    -- Per-class Vieta-parity caps:
    (hv24 : f24 ≤ x40 + x4p) (hv26 : f26 ≤ x60 + x6p) (hv210 : f210 ≤ x100 + x10p)
    (hv42 : f42 ≤ 3 * (x20 + x2p)) (hv46 : f46 ≤ 3 * (x60 + x6p)) (hv410 : f410 ≤ 3 * (x100 + x10p))
    (hv62 : f62 ≤ 5 * (x20 + x2p)) (hv64 : f64 ≤ 5 * (x40 + x4p)) (hv610 : f610 ≤ 5 * (x100 + x10p))
    (hv102 : f102 ≤ 9 * (x20 + x2p)) (hv104 : f104 ≤ 9 * (x40 + x4p)) (hv106 : f106 ≤ 9 * (x60 + x6p))
    -- Per-class `V_a^0` column lower bounds (splitting `V_a = V_a^0 ⊔ V_a^+`, where `V_a^0` gets 0 self-edges
    -- and at most `(b - 1) * x_{a,0}` from each lower class `V_b`, `b < a`):
    (hcol20 : 2 * x20 ≤ f42 + f62 + f102 + qin2)
    (hcol40 : 3 * x40 ≤ f64 + f104 + qin4)
    (hcol60 : 2 * x60 ≤ f106 + qin6)
    (hcol100 : x100 ≤ qin10)
    (hcol2 : f22 + f42 + f62 + f102 + qin2 = 2 * (x20 + x2p))
    (hcol4 : f24 + f44 + f64 + f104 + qin4 = 4 * (x40 + x4p))
    (hcol6 : f26 + f46 + f66 + f106 + qin6 = 6 * (x60 + x6p))
    (hcol10 : f210 + f410 + f610 + f1010 + qin10 = 10 * (x100 + x10p)) :
    (3 / 118 : ℚ) * (x20 + x2p + x40 + x4p + x60 + x6p + x100 + x10p) ≤
      qin2 + qin4 + qin6 + qin10 + qout2 + qout4 + qout6 + qout10 := by
  -- Exact coeff-1 Farkas dual (`u2 = 3/236, u4 = 6/236, u6 = 21/236`, certified in `#173`):
  have h1 : f42 + f62 + f102 ≤ 4 * (x40 + x4p) + 6 * (x60 + x6p) + 10 * (x100 + x10p) := by linarith
  have h2 : f64 + f104 ≤ 6 * (x60 + x6p) + 10 * (x100 + x10p) := by linarith
  have h3 : f106 ≤ 10 * (x100 + x10p) := by linarith
  linarith [hcol20, hcol40, hcol60, hcol100, hdrop2, hdrop4, hdrop6, hdrop10, h1, h2, h3]

end OddPerfect.Paper.Model3ADivVieta
