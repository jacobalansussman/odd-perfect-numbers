import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace OddPerfect.Paper.KFoldCollision

/-- **Step 1 (Unique Factorization Injectivity on Multisets of Primes)**:
Two multisets of prime natural numbers with equal products are identical. -/
theorem prime_multiset_prod_inj {m₁ m₂ : Multiset ℕ}
    (h₁ : ∀ p ∈ m₁, Nat.Prime p) (h₂ : ∀ p ∈ m₂, Nat.Prime p)
    (hprod : m₁.prod = m₂.prod) : m₁ = m₂ := by
  have h1 := Nat.primeFactorsList_unique (l := m₁.toList) (n := m₁.prod)
    (by simp) (fun p hp => h₁ p (Multiset.mem_toList.mp hp))
  have h2 := Nat.primeFactorsList_unique (l := m₂.toList) (n := m₂.prod)
    (by simp) (fun p hp => h₂ p (Multiset.mem_toList.mp hp))
  rw [hprod] at h1
  have hperm : m₁.toList.Perm m₂.toList := h1.trans h2.symm
  have hcoe : (m₁.toList : Multiset ℕ) = (m₂.toList : Multiset ℕ) := Quot.sound hperm
  simpa using hcoe

/-- Pure-`ℕ` Finset Cauchy–Schwarz: `(∑_{b ∈ H} c b)^2 ≤ H.card * ∑_{b ∈ H} (c b)^2`. -/
lemma finset_sq_sum_le_card_mul_sum_sq {β : Type*} [DecidableEq β]
    (H : Finset β) (c : β → ℕ) :
    (∑ b ∈ H, c b) ^ 2 ≤ H.card * ∑ b ∈ H, (c b) ^ 2 := by
  have hnn : (0 : ℚ) ≤ ∑ a ∈ H, ∑ b ∈ H, ((c a : ℚ) - (c b : ℚ)) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexp : ∑ a ∈ H, ∑ b ∈ H, ((c a : ℚ) - (c b : ℚ)) ^ 2 =
      2 * (H.card : ℚ) * (∑ a ∈ H, (c a : ℚ) ^ 2) - 2 * (∑ a ∈ H, (c a : ℚ)) ^ 2 := by
    have h1 : ∀ a ∈ H, ∑ b ∈ H, ((c a : ℚ) - (c b : ℚ)) ^ 2 =
        (H.card : ℚ) * (c a : ℚ) ^ 2 - 2 * (c a : ℚ) * (∑ b ∈ H, (c b : ℚ)) + ∑ b ∈ H, (c b : ℚ) ^ 2 := by
      intro a _
      have : ∀ b, ((c a : ℚ) - (c b : ℚ)) ^ 2 = (c a : ℚ) ^ 2 - 2 * (c a : ℚ) * (c b : ℚ) + (c b : ℚ) ^ 2 :=
        fun b => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ H, (2 : ℚ) * (c x : ℚ) = 2 * ∑ x ∈ H, (c x : ℚ) := (Finset.mul_sum _ _ _).symm
    have h3 : ∑ x ∈ H, (c x : ℚ) * 2 = (∑ x ∈ H, (c x : ℚ)) * 2 := (Finset.sum_mul _ _ _).symm
    rw [h2]
    ring
  have hq : (∑ b ∈ H, (c b : ℚ)) ^ 2 ≤ (H.card : ℚ) * ∑ b ∈ H, (c b : ℚ) ^ 2 := by linarith
  have hcast : (((∑ b ∈ H, c b) ^ 2 : ℕ) : ℚ) ≤ ((H.card * ∑ b ∈ H, (c b) ^ 2 : ℕ) : ℚ) := by
    simpa [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul] using hq
  exact_mod_cast hcast

/-- Ordered nontrivial collision count of `f : α → β` on a Finset `U`. -/
def orderedCollisions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (f : α → β) : ℕ :=
  ((U ×ˢ U).filter fun uv => uv.1 ≠ uv.2 ∧ f uv.1 = f uv.2).card

/-- **Step 2 (Exact `ℕ` Fiber Cauchy–Schwarz Collision Lower Bound)**:
If `f` maps `U` into a Finset `H` of size `d`, then
`U.card ^ 2 ≤ H.card * (U.card + orderedCollisions U f)`! -/
theorem fiber_cauchy_schwarz_collision {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (H : Finset β) (f : α → β) (hmap : ∀ u ∈ U, f u ∈ H) :
    U.card ^ 2 ≤ H.card * (U.card + orderedCollisions U f) := by
  set fib : β → Finset α := fun b => U.filter fun u => f u = b
  have hsum_card : ∑ b ∈ H, (fib b).card = U.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u; simp only [Finset.mem_biUnion, fib, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hu, _⟩ => hu, fun hu => ⟨f u, hmap u hu, hu, rfl⟩⟩
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun u hu1 hu2 => hne ?_
      exact ((Finset.mem_filter.mp hu1).2.symm).trans (Finset.mem_filter.mp hu2).2
  have hsum_sq : ∑ b ∈ H, (fib b).card ^ 2 = U.card + orderedCollisions U f := by
    have hdiag : ((U ×ˢ U).filter fun uv => f uv.1 = f uv.2).card =
        U.card + orderedCollisions U f := by
      unfold orderedCollisions
      have hpart : (U ×ˢ U).filter (fun uv => f uv.1 = f uv.2) =
          ((U ×ˢ U).filter fun uv => uv.1 = uv.2) ∪
          ((U ×ˢ U).filter fun uv => uv.1 ≠ uv.2 ∧ f uv.1 = f uv.2) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
        constructor
        · rintro ⟨huv, hf⟩
          by_cases heq : u = v
          · exact Or.inl ⟨huv, heq⟩
          · exact Or.inr ⟨huv, heq, hf⟩
        · rintro (⟨huv, rfl⟩ | ⟨huv, _, hf⟩)
          · exact ⟨huv, rfl⟩
          · exact ⟨huv, hf⟩
      have hdisj : Disjoint ((U ×ˢ U).filter fun uv => uv.1 = uv.2)
          ((U ×ˢ U).filter fun uv => uv.1 ≠ uv.2 ∧ f uv.1 = f uv.2) := by
        refine Finset.disjoint_left.mpr fun uv h1 h2 => ?_
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
      have hdiag_card : ((U ×ˢ U).filter fun uv => uv.1 = uv.2).card = U.card := by
        refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
        · intro uv huv; exact (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
        · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
          have hv1 : u1 = v1 := (Finset.mem_filter.mp h1).2
          have hv2 : u2 = v2 := (Finset.mem_filter.mp h2).2
          dsimp only at heq; subst heq; subst hv1; subst hv2; rfl
        · intro u hu; exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
      rw [hpart, Finset.card_union_of_disjoint hdisj, hdiag_card]
    rw [← hdiag]
    have hbi : (U ×ˢ U).filter (fun uv => f uv.1 = f uv.2) = H.biUnion fun b => fib b ×ˢ fib b := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, fib]
      constructor
      · rintro ⟨⟨hu, hv⟩, hf⟩; exact ⟨f u, hmap u hu, ⟨hu, rfl⟩, ⟨hv, hf.symm⟩⟩
      · rintro ⟨b, _, ⟨hu, hfu⟩, ⟨hv, hfv⟩⟩; exact ⟨⟨hu, hv⟩, hfu.trans hfv.symm⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_product, sq]
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 => hne ?_
      have hu1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have hu2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      exact hu1.symm.trans hu2
  have hcs := finset_sq_sum_le_card_mul_sum_sq H (fun b => (fib b).card)
  rw [hsum_card, hsum_sq] at hcs
  exact hcs

/-- **Step 3 (Bounded Prime-Divisor Count in `[Q, ∞)`)**:
If `0 < N < Q ^ (D + 1)` (`2 ≤ Q`), any Finset `F` of primes `q ≥ Q` dividing `N` has `F.card ≤ D`. -/
theorem prime_divisors_card_le_of_lt_pow {N Q D : ℕ} {F : Finset ℕ}
    (hN : 0 < N) (hQ : 2 ≤ Q) (hlt : N < Q ^ (D + 1))
    (hF_prime : ∀ q ∈ F, Nat.Prime q)
    (hF_ge : ∀ q ∈ F, Q ≤ q)
    (hF_dvd : ∀ q ∈ F, q ∣ N) :
    F.card ≤ D := by
  have hprod_dvd : (∏ q ∈ F, q) ∣ N :=
    Finset.prod_primes_dvd N (fun q hq => (hF_prime q hq).prime) hF_dvd
  have hprod_le : ∏ q ∈ F, q ≤ N := Nat.le_of_dvd hN hprod_dvd
  have hQpow_le : Q ^ F.card ≤ ∏ q ∈ F, q := by
    have h1 := Finset.prod_le_prod' (s := F) (f := fun _ => Q) (g := fun q => q) (fun q hq => hF_ge q hq)
    simpa [Finset.prod_const] using h1
  by_contra hgt
  have hge : D + 1 ≤ F.card := by omega
  have hpow_mono : Q ^ (D + 1) ≤ Q ^ F.card := Nat.pow_le_pow_right (by omega) hge
  omega

/-- **Step 4 (`Theorem R25-1` Global $k$-Fold Product-Collision Sum Inequality)**:
Given ambient `k`-multiset set `Utot`, modulus set `Qset` of primes `q ≥ Q` (`Q ≥ 2`),
per-modulus subset `Uq q ⊆ Utot`, subgroup map `fq q : α → β` into `Hq q` of size `≤ d` (`d ≥ 1`),
injective product map `prodVal : α → ℕ` with `∀ u ∈ Utot, lo ≤ prodVal u ∧ prodVal u ≤ hi`,
`hi - lo < Q ^ (D + 1)`, and `∀ q ∈ Qset, ∀ u v ∈ Uq q, fq q u = fq q v → q ∣ Int.natAbs ((prodVal u : ℤ) - prodVal v)`:
we obtain the exact global collision inequality (both in `ℕ` and in `ℚ`):
`∑ q ∈ Qset, (Uq q).card ^ 2 ≤ d * (∑ q ∈ Qset, (Uq q).card + D * Utot.card * (Utot.card - 1))`! -/
theorem kfold_collision_global_sum_bound
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Utot : Finset α) (Qset : Finset ℕ)
    (Uq : ℕ → Finset α) (Hq : ℕ → Finset β) (fq : ℕ → α → β)
    (prodVal : α → ℕ) (Q d D lo hi : ℕ)
    (hQ2 : 2 ≤ Q) (hd : 1 ≤ d)
    (hQ_prime : ∀ q ∈ Qset, Nat.Prime q)
    (hQ_ge : ∀ q ∈ Qset, Q ≤ q)
    (hUq_sub : ∀ q ∈ Qset, Uq q ⊆ Utot)
    (hHq_card : ∀ q ∈ Qset, (Hq q).card ≤ d)
    (hfq_map : ∀ q ∈ Qset, ∀ u ∈ Uq q, fq q u ∈ Hq q)
    (hprod_inj : Set.InjOn prodVal Utot)
    (hprod_lo : ∀ u ∈ Utot, lo ≤ prodVal u)
    (hprod_hi : ∀ u ∈ Utot, prodVal u ≤ hi)
    (hgap : hi - lo < Q ^ (D + 1))
    (hdvd : ∀ q ∈ Qset, ∀ u ∈ Uq q, ∀ v ∈ Uq q, fq q u = fq q v →
      q ∣ Int.natAbs ((prodVal u : ℤ) - (prodVal v : ℤ))) :
    (∑ q ∈ Qset, (Uq q).card ^ 2) ≤
      d * ((∑ q ∈ Qset, (Uq q).card) + D * (Utot.card * (Utot.card - 1))) ∧
    (∑ q ∈ Qset, (((Uq q).card : ℚ) ^ 2 / (d : ℚ) - ((Uq q).card : ℚ))) ≤
      (D : ℚ) * (Utot.card : ℚ) * ((Utot.card - 1 : ℕ) : ℚ) := by
  -- 1. Sum per-modulus Cauchy–Schwarz over `q ∈ Qset`:
  have hper_q : ∀ q ∈ Qset, (Uq q).card ^ 2 ≤ d * ((Uq q).card + orderedCollisions (Uq q) (fq q)) := by
    intro q hq
    have h1 := fiber_cauchy_schwarz_collision (Uq q) (Hq q) (fq q) (hfq_map q hq)
    exact le_trans h1 (Nat.mul_le_mul_right _ (hHq_card q hq))
  have hsum_q : ∑ q ∈ Qset, (Uq q).card ^ 2 ≤
      d * ((∑ q ∈ Qset, (Uq q).card) + ∑ q ∈ Qset, orderedCollisions (Uq q) (fq q)) := by
    calc ∑ q ∈ Qset, (Uq q).card ^ 2
        ≤ ∑ q ∈ Qset, d * ((Uq q).card + orderedCollisions (Uq q) (fq q)) := Finset.sum_le_sum hper_q
      _ = d * ∑ q ∈ Qset, ((Uq q).card + orderedCollisions (Uq q) (fq q)) := (Finset.mul_sum _ _ _).symm
      _ = d * ((∑ q ∈ Qset, (Uq q).card) + ∑ q ∈ Qset, orderedCollisions (Uq q) (fq q)) := by
          rw [Finset.sum_add_distrib]
  -- 2. Swap sums over `q ∈ Qset` and off-diagonal pairs `(u, v) ∈ Utot × Utot`:
  set offDiag : Finset (α × α) := (Utot ×ˢ Utot).filter fun uv => uv.1 ≠ uv.2
  have hoff_card : offDiag.card = Utot.card * (Utot.card - 1) := by
    have hpart : Utot ×ˢ Utot = ((Utot ×ˢ Utot).filter fun uv => uv.1 = uv.2) ∪ offDiag := by
      ext ⟨u, v⟩; simp only [offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      tauto
    have hdisj : Disjoint ((Utot ×ˢ Utot).filter fun uv => uv.1 = uv.2) offDiag := by
      refine Finset.disjoint_left.mpr fun uv h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hdiag : ((Utot ×ˢ Utot).filter fun uv => uv.1 = uv.2).card = Utot.card := by
      refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
      · intro uv huv; exact (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
      · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
        have hv1 : u1 = v1 := (Finset.mem_filter.mp h1).2
        have hv2 : u2 = v2 := (Finset.mem_filter.mp h2).2
        dsimp only at heq; subst heq; subst hv1; subst hv2; rfl
      · intro u hu; exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
    have htot := congrArg Finset.card hpart
    rw [Finset.card_product, Finset.card_union_of_disjoint hdisj, hdiag] at htot
    cases hc : Utot.card with
    | zero =>
      rw [hc] at htot; simp at htot; exact htot.symm
    | succ n =>
      rw [hc] at htot
      have hmul_eq : (n + 1) * (n + 1) = (n + 1) + (n + 1) * n := by ring
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]; omega
  have hswap : ∑ q ∈ Qset, orderedCollisions (Uq q) (fq q) ≤ D * offDiag.card := by
    have h1 : ∑ q ∈ Qset, orderedCollisions (Uq q) (fq q) ≤
        ∑ q ∈ Qset, (offDiag.filter fun uv => q ∣ Int.natAbs ((prodVal uv.1 : ℤ) - (prodVal uv.2 : ℤ))).card := by
      refine Finset.sum_le_sum fun q hq => ?_
      unfold orderedCollisions
      refine Finset.card_le_card fun ⟨u, v⟩ huv => ?_
      simp only [Finset.mem_filter, Finset.mem_product] at huv
      rcases huv with ⟨⟨hu, hv⟩, hne, hfeq⟩
      simp only [offDiag, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hUq_sub q hq hu, hUq_sub q hq hv⟩, hne⟩, hdvd q hq u hu v hv hfeq⟩
    have h2 : (∑ q ∈ Qset, (offDiag.filter fun uv => q ∣ Int.natAbs ((prodVal uv.1 : ℤ) - (prodVal uv.2 : ℤ))).card) =
        ∑ uv ∈ offDiag, (Qset.filter fun q => q ∣ Int.natAbs ((prodVal uv.1 : ℤ) - (prodVal uv.2 : ℤ))).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    have h3 : ∑ uv ∈ offDiag, (Qset.filter fun q => q ∣ Int.natAbs ((prodVal uv.1 : ℤ) - (prodVal uv.2 : ℤ))).card ≤
        ∑ _uv ∈ offDiag, D := by
      refine Finset.sum_le_sum fun ⟨u, v⟩ huv => ?_
      simp only [offDiag, Finset.mem_filter, Finset.mem_product] at huv
      rcases huv with ⟨⟨hu, hv⟩, hne⟩
      have hp_ne : prodVal u ≠ prodVal v := fun heq => hne (hprod_inj hu hv heq)
      have hpos : 0 < Int.natAbs ((prodVal u : ℤ) - (prodVal v : ℤ)) := by
        have : (prodVal u : ℤ) - (prodVal v : ℤ) ≠ 0 := by omega
        exact Int.natAbs_pos.mpr this
      have hlt_pow : Int.natAbs ((prodVal u : ℤ) - (prodVal v : ℤ)) < Q ^ (D + 1) := by
        have hu1 := hprod_lo u hu; have hu2 := hprod_hi u hu
        have hv1 := hprod_lo v hv; have hv2 := hprod_hi v hv
        have hle : Int.natAbs ((prodVal u : ℤ) - (prodVal v : ℤ)) ≤ hi - lo := by omega
        omega
      exact prime_divisors_card_le_of_lt_pow hpos hQ2 hlt_pow
        (fun q hq => hQ_prime q (Finset.mem_filter.mp hq).1)
        (fun q hq => hQ_ge q (Finset.mem_filter.mp hq).1)
        (fun q hq => (Finset.mem_filter.mp hq).2)
    have h4 : ∑ _uv ∈ offDiag, D = D * offDiag.card := by
      simp [Finset.sum_const, mul_comm]
    omega
  have hnat : ∑ q ∈ Qset, (Uq q).card ^ 2 ≤
      d * ((∑ q ∈ Qset, (Uq q).card) + D * (Utot.card * (Utot.card - 1))) := by
    rw [hoff_card] at hswap
    exact le_trans hsum_q (Nat.mul_le_mul_left d (Nat.add_le_add_left hswap _))
  refine ⟨hnat, ?_⟩
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hq_nat : ((∑ q ∈ Qset, (Uq q).card ^ 2 : ℕ) : ℚ) ≤
      ((d * ((∑ q ∈ Qset, (Uq q).card) + D * (Utot.card * (Utot.card - 1))) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq_nat
  have hsum_div : ∑ q ∈ Qset, (((Uq q).card : ℚ) ^ 2 / (d : ℚ) - ((Uq q).card : ℚ)) =
      (∑ q ∈ Qset, ((Uq q).card : ℚ) ^ 2) / (d : ℚ) - ∑ q ∈ Qset, ((Uq q).card : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  rw [hsum_div, sub_le_iff_le_add, div_le_iff₀ hd_pos]
  nlinarith only [hq_nat]

end OddPerfect.Paper.KFoldCollision
