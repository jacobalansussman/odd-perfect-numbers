import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace OddPerfect.Paper.CompositeFM48

/-! ## Section 1: Exact Wrap-Around `d`-Fold Multiset Pigeonhole -/

/-- All `d`-fold products (with repetition) of elements from `S`. -/
def prodSet (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | d + 1 => (prodSet S d).biUnion fun u => S.image fun p => p * u

private lemma prodSet_mono {S T : Finset ℕ} (h : S ⊆ T) : ∀ d, prodSet S d ⊆ prodSet T d
  | 0 => Finset.Subset.rfl
  | d + 1 => fun _ hu => by
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩; rcases Finset.mem_image.mp huv with ⟨p, hp, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨v, prodSet_mono h d hv, Finset.mem_image.mpr ⟨p, h hp, rfl⟩⟩

private lemma prodSet_insert_succ (p : ℕ) (S : Finset ℕ) :
    ∀ d, prodSet (insert p S) (d + 1) = prodSet S (d + 1) ∪ (prodSet (insert p S) d).image (p * ·)
  | 0 => by
    ext u; simp only [prodSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_insert, exists_eq_left]
    exact ⟨fun ⟨q, hq, hu⟩ => hq.elim (fun h => Or.inr (h ▸ hu)) (fun h => Or.inl ⟨q, h, hu⟩),
      fun h => h.elim (fun ⟨q, hq, hu⟩ => ⟨q, Or.inr hq, hu⟩) (fun hu => ⟨p, Or.inl rfl, hu⟩)⟩
  | d + 1 => by
    ext u; simp only [Finset.mem_union]; constructor
    · intro hu; rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩; rcases Finset.mem_image.mp huv with ⟨q, hq, rfl⟩
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · exact Or.inr (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      · rw [prodSet_insert_succ p S d] at hv; rcases Finset.mem_union.mp hv with hvS | hvI
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_image.mpr ⟨q, hqS, rfl⟩⟩)
        · rcases Finset.mem_image.mp hvI with ⟨w, hw, rfl⟩
          exact Or.inr (Finset.mem_image.mpr ⟨q * w,
            Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨q, Finset.mem_insert_of_mem hqS, rfl⟩⟩, by ring⟩)
    · rintro (huS | huI)
      · exact prodSet_mono (Finset.subset_insert p S) (d + 2) huS
      · rcases Finset.mem_image.mp huI with ⟨v, hv, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨p, Finset.mem_insert_self p S, rfl⟩⟩

private lemma not_dvd_of_mem_prodSet {p : ℕ} {S : Finset ℕ} (hp : Nat.Prime p)
    (hpS : p ∉ S) (hS : ∀ q ∈ S, Nat.Prime q) : ∀ d u, u ∈ prodSet S d → ¬ p ∣ u
  | 0, u, hu => by rw [prodSet, Finset.mem_singleton] at hu; subst hu; exact hp.not_dvd_one
  | d + 1, _, hu => fun hdvd => by
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩; rcases Finset.mem_image.mp huv with ⟨q, hq, rfl⟩
    rcases hp.dvd_mul.mp hdvd with hpq | hpv
    · exact hpS (((Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq) ▸ hq)
    · exact not_dvd_of_mem_prodSet hp hpS hS d v hv hpv

/-- Exact unique-factorization cardinality: `(prodSet S d).card = Nat.choose (S.card + d - 1) d`. -/
theorem prodSet_card (S : Finset ℕ) :
    ∀ d, (∀ q ∈ S, Nat.Prime q) → S.Nonempty → (prodSet S d).card = Nat.choose (S.card + d - 1) d := by
  induction S using Finset.induction_on with
  | empty => intro _ _ hne; exact False.elim (Finset.not_nonempty_empty hne)
  | @insert p S hpS ihS =>
    intro d hS _; have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    induction d with
    | zero => simp [prodSet]
    | succ d ihd =>
      rw [prodSet_insert_succ p S d]
      have hdisj : Disjoint (prodSet S (d + 1)) ((prodSet (insert p S) d).image (p * ·)) :=
        Finset.disjoint_left.mpr fun _ huS huI => by
          rcases Finset.mem_image.mp huI with ⟨v, _, rfl⟩
          exact not_dvd_of_mem_prodSet hp hpS hS' (d + 1) (p * v) huS (dvd_mul_right p v)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), ihd]
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · have hem : prodSet ∅ (d + 1) = ∅ := by ext u; simp [prodSet]
        rw [hem, Finset.card_empty, zero_add]
        simp [Nat.choose_self]
      · rw [ihS (d + 1) hS' hSne, Finset.card_insert_of_notMem hpS]
        have hpos : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
        rw [show S.card + (d + 1) - 1 = S.card + d by omega, show S.card + 1 + d - 1 = S.card + d by omega,
          show S.card + 1 + (d + 1) - 1 = S.card + d + 1 by omega, add_comm, ← Nat.choose_succ_succ]

private lemma prodSet_subset_filter {Q Y_min Y : ℕ} {S : Finset ℕ} {H : Finset (ZMod Q)}
    (hR : ∀ p ∈ S, Y_min < p ∧ p ≤ Y) (h1 : (1 : ZMod Q) ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hSH : ∀ p ∈ S, (p : ZMod Q) ∈ H) :
    ∀ d u, u ∈ prodSet S d → (Y_min + 1) ^ d ≤ u ∧ u ≤ Y ^ d ∧ (u : ZMod Q) ∈ H
  | 0, u, hu => by rw [prodSet, Finset.mem_singleton] at hu; subst hu; simpa using h1
  | d + 1, _, hu => by
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩; rcases Finset.mem_image.mp huv with ⟨p, hp, rfl⟩
    have ⟨hlo, hhi, hH⟩ := prodSet_subset_filter hR h1 hmul hSH d v hv; have ⟨hp1, hp2⟩ := hR p hp
    exact ⟨by rw [pow_succ']; exact Nat.mul_le_mul (by omega) hlo,
      by rw [pow_succ']; exact Nat.mul_le_mul hp2 hhi, by rw [Nat.cast_mul]; exact hmul _ (hSH p hp) _ hH⟩

private lemma Ico_filter_mod_le_short {Q : ℕ} (H : Finset (ZMod Q)) (A r : ℕ) (hr : r ≤ Q) :
    ((Finset.Ico A (A + r)).filter (fun u : ℕ => (u : ZMod Q) ∈ H)).card ≤ min H.card r := by
  refine le_min ?_ ((Finset.card_filter_le _ _).trans (by simp))
  set F : Finset ℕ := (Finset.Ico A (A + r)).filter (fun u : ℕ => (u : ZMod Q) ∈ H)
  have hinj : Set.InjOn (fun u : ℕ => (u : ZMod Q)) (F : Set ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
    have hj' := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
    have hmod := (ZMod.natCast_eq_natCast_iff' i j Q).mp hij
    have hdi := Nat.div_add_mod i Q; have hdj := Nat.div_add_mod j Q
    have hq : i / Q = j / Q := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_left Q (by omega : i / Q + 1 ≤ j / Q)
        have : Q * (i / Q + 1) = Q * (i / Q) + Q := by ring
        omega
      · have := Nat.mul_le_mul_left Q (by omega : j / Q + 1 ≤ i / Q)
        have : Q * (j / Q + 1) = Q * (j / Q) + Q := by ring
        omega
    rw [hq] at hdi; omega
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card fun _ hx => by rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2

private lemma Ico_filter_mod_le {Q : ℕ} (H : Finset (ZMod Q)) (A t ρ : ℕ) (hρ : ρ ≤ Q) :
    ((Finset.Ico A (A + (t * Q + ρ))).filter (fun u : ℕ => (u : ZMod Q) ∈ H)).card ≤ H.card * t + min H.card ρ := by
  induction t with
  | zero => simpa using Ico_filter_mod_le_short H A ρ hρ
  | succ t ih =>
    have hsplit : Finset.Ico A (A + ((t + 1) * Q + ρ)) =
        Finset.Ico A (A + (t * Q + ρ)) ∪ Finset.Ico (A + (t * Q + ρ)) (A + (t * Q + ρ) + Q) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_union]; have : (t + 1) * Q = t * Q + Q := by ring
      omega
    have hdisj : Disjoint (Finset.Ico A (A + (t * Q + ρ))) (Finset.Ico (A + (t * Q + ρ)) (A + (t * Q + ρ) + Q)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by rw [Finset.mem_Ico] at h1 h2; omega
    have hblk := (Ico_filter_mod_le_short H (A + (t * Q + ρ)) Q le_rfl).trans (min_le_left _ _)
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have : H.card * (t + 1) = H.card * t + H.card := by ring
    omega

/-- Exact wrap-around `d`-fold multiset pigeonhole inequality. -/
theorem wraparound_multiset_pigeonhole {Q Y_min Y d t ρ : ℕ} {S : Finset ℕ} {H : Finset (ZMod Q)}
    (hS_prime : ∀ p ∈ S, Nat.Prime p) (hS_ne : S.Nonempty) (hS_range : ∀ p ∈ S, Y_min < p ∧ p ≤ Y)
    (hH_one : (1 : ZMod Q) ∈ H) (hH_mul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hS_H : ∀ p ∈ S, (p : ZMod Q) ∈ H)
    (hdiv : Y ^ d + 1 - (Y_min + 1) ^ d ≤ t * Q + ρ) (hρ : ρ ≤ Q) :
    Nat.choose (S.card + d - 1) d ≤ H.card * t + min H.card ρ := by
  rw [← prodSet_card S d hS_prime hS_ne]
  have hsub : prodSet S d ⊆ (Finset.Ico ((Y_min + 1) ^ d)
      ((Y_min + 1) ^ d + (t * Q + ρ))).filter (fun u => (u : ZMod Q) ∈ H) := fun u hu => by
    have ⟨hlo, hhi, hH⟩ := prodSet_subset_filter hS_range hH_one hH_mul hS_H d u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, by omega⟩, hH⟩
  exact (Finset.card_le_card hsub).trans (Ico_filter_mod_le H ((Y_min + 1) ^ d) t ρ hρ)

/-! ## Section 2: Geometric-Sum Power Sandwiches `G_m(p^m)` -/

/-- `phiSq m p = G_m(p^m) = ∑_{j=0}^{m-1} p^{j*m}` (equals `Φ_{m^2}(p)` when `m` is prime; for composite `m`, e.g. `m = 4, p = 2`, `G_4(2^4) = 4369` whereas `Φ_{16}(2) = 2^8 + 1 = 257 < 4096`). -/
def phiSq (m p : ℕ) : ℕ := ∑ j ∈ Finset.range m, p ^ (j * m)

private lemma geom_sum_mul_pred (b k : ℕ) (hb : 1 ≤ b) : (b - 1) * ∑ j ∈ Finset.range k, b ^ j + 1 = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep : (b - 1) * b ^ k + b ^ k = b ^ (k + 1) := by
      have h1 := (add_mul (b - 1) 1 (b ^ k)).symm; rw [one_mul, Nat.sub_add_cancel hb] at h1; rw [h1, pow_succ']
    omega

private lemma add_one_pow_ge (a m : ℕ) : a ^ m + m * a ^ (m - 1) ≤ (a + 1) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hmul := Nat.mul_le_mul_left (a + 1) ih; rw [← pow_succ'] at hmul
      have h1 : (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) =
          a ^ (n + 1 + 1) + (n + 1 + 1) * a ^ (n + 1) + (n + 1) * a ^ n := by ring
      simp only [Nat.add_sub_cancel] at ih hmul ⊢; omega

/-- Universal sandwich `(p^(m-1))^m < G_m(p^m) < (p^(m-1)+1)^m` for `phiSq m p` (`m ≥ 3, p ≥ 2`). -/
theorem phi_sq_m_pow_sandwich {m p : ℕ} (hm : 3 ≤ m) (hp : 2 ≤ p) :
    (p ^ (m - 1)) ^ m < phiSq m p ∧ phiSq m p < (p ^ (m - 1) + 1) ^ m := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsplit : phiSq m p = (∑ j ∈ Finset.range (m - 1), (p ^ m) ^ j) + (p ^ (m - 1)) ^ m := by
    unfold phiSq
    rw [show Finset.range m = Finset.range ((m - 1) + 1) by rw [← hm_eq], Finset.sum_range_succ]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by rw [mul_comm, pow_mul]) (pow_mul _ _ _)
  constructor
  · have hge1 : 1 ≤ ∑ j ∈ Finset.range (m - 1), (p ^ m) ^ j := by
      simpa using Finset.single_le_sum (f := fun j => (p ^ m) ^ j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : 0 < m - 1))
    omega
  · have hpm_ge : 2 * p ^ (m - 1) ≤ p ^ m := by
      rw [show p ^ m = p * p ^ (m - 1) by conv_lhs => rw [hm_eq, pow_succ']]
      exact Nat.mul_le_mul_right _ hp
    have hpm1_pos : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have hg := geom_sum_mul_pred (p ^ m) (m - 1) (by omega)
    have hpow : (p ^ m) ^ (m - 1) = p ^ (m - 1) * (p ^ (m - 1)) ^ (m - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
      have hmul_eq : m * (m - 1) = (m - 1) + (m - 1) * (m - 1) := by
        have := (add_mul 1 (m - 1) (m - 1)).symm
        rw [one_mul, show 1 + (m - 1) = m by omega] at this
        exact this.symm
      exact hmul_eq
    have hlt_mul : (p ^ m - 1) * ∑ j ∈ Finset.range (m - 1), (p ^ m) ^ j <
        (p ^ m - 1) * (m * (p ^ (m - 1)) ^ (m - 1)) := by
      have hcoef : p ^ (m - 1) < (p ^ m - 1) * m := by have := Nat.mul_le_mul_left (p ^ m - 1) hm; omega
      have hpos_pow : 0 < (p ^ (m - 1)) ^ (m - 1) := Nat.pow_pos (Nat.pow_pos (by omega : 0 < p))
      have h1 := Nat.mul_lt_mul_of_pos_right hcoef hpos_pow
      rw [mul_assoc] at h1; omega
    have hlt := Nat.lt_of_mul_lt_mul_left hlt_mul; have hbin := add_one_pow_ge (p ^ (m - 1)) m; omega

/-- Corollary: `phiSq m p = G_m(p^m)` is never a perfect `m`-th power for `m ≥ 3, p ≥ 2`. -/
theorem phi_sq_not_mth_pow {m p : ℕ} (hm : 3 ≤ m) (hp : 2 ≤ p) (q : ℕ) : phiSq m p ≠ q ^ m := by
  have ⟨h1, h2⟩ := phi_sq_m_pow_sandwich hm hp; intro heq; rw [heq] at h1 h2
  rcases le_or_gt q (p ^ (m - 1)) with hle | hgt
  · exact not_lt_of_ge (Nat.pow_le_pow_left hle m) h1
  · exact not_lt_of_ge (Nat.pow_le_pow_left (by omega : p ^ (m - 1) + 1 ≤ q) m) h2

/-- Quadratic sandwich `p^2 < p^2 + p + 1 < (p+1)^2` and non-squareness. -/
theorem phi3_sq_sandwich {p : ℕ} (hp : 1 ≤ p) : p ^ 2 < p ^ 2 + p + 1 ∧ p ^ 2 + p + 1 < (p + 1) ^ 2 := by
  have hsq : (p + 1) ^ 2 = p ^ 2 + 2 * p + 1 := by ring
  omega

/-- Discriminant sandwich `(k^2-4)^2 < D(k) < (k^2-3)^2` for `k ≥ 5` (`disc_k_not_square` covers `k ≥ 1`). -/
theorem disc_k_sandwich {k : ℤ} (hk : 5 ≤ k) :
    (k ^ 2 - 4) ^ 2 < k ^ 4 - 6 * k ^ 2 - 4 * k - 3 ∧ k ^ 4 - 6 * k ^ 2 - 4 * k - 3 < (k ^ 2 - 3) ^ 2 := by
  have h1 : (k ^ 4 - 6 * k ^ 2 - 4 * k - 3) - (k ^ 2 - 4) ^ 2 = 2 * (k - 5) ^ 2 + 16 * (k - 5) + 11 := by ring
  have h2 : (k ^ 2 - 3) ^ 2 - (k ^ 4 - 6 * k ^ 2 - 4 * k - 3) = 4 * k + 12 := by ring
  have hsq : 0 ≤ (k - 5) ^ 2 := sq_nonneg (k - 5)
  constructor <;> linarith only [h1, h2, hsq, hk]

/-- `D(k)` is never a square for any `k ≥ 1`. -/
theorem disc_k_not_square {k : ℤ} (hk : 1 ≤ k) (s : ℤ) : k ^ 4 - 6 * k ^ 2 - 4 * k - 3 ≠ s ^ 2 := by
  intro hs; set t : ℤ := |s|; have ht : t ^ 2 = k ^ 4 - 6 * k ^ 2 - 4 * k - 3 := by rw [sq_abs, hs]
  have ht0 : 0 ≤ t := abs_nonneg s
  by_cases hk5 : 5 ≤ k
  · have ⟨hlo, hhi⟩ := disc_k_sandwich hk5; have hb : 0 ≤ k ^ 2 - 4 := by nlinarith only [hk5]
    rcases le_or_gt t (k ^ 2 - 4) with hle | hgt
    · have : t ^ 2 ≤ (k ^ 2 - 4) ^ 2 := by nlinarith only [ht0, hle]
      linarith only [this, ht, hlo]
    · have hgt' : k ^ 2 - 3 ≤ t := by omega
      have : (k ^ 2 - 3) ^ 2 ≤ t ^ 2 := by nlinarith only [hb, hgt']
      linarith only [this, ht, hhi]
  · interval_cases k
    · norm_num at ht; nlinarith only [ht, sq_nonneg t]
    · norm_num at ht; nlinarith only [ht, sq_nonneg t]
    · norm_num at ht; rcases le_or_gt t 3 with h | h
      · nlinarith only [ht, ht0, h]
      · have h4 : 4 ≤ t := Int.add_one_le_of_lt h; nlinarith only [ht, h4]
    · norm_num at ht; rcases le_or_gt t 11 with h | h
      · nlinarith only [ht, ht0, h]
      · have h12 : 12 ≤ t := Int.add_one_le_of_lt h; nlinarith only [ht, h12]

end OddPerfect.Paper.CompositeFM48
