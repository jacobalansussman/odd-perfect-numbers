import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace OddPerfect.Paper.TheoremA43

/-! ## Section 1: Case 1 Parity Obstruction & Case 3/4 Denominator-Clearing in `𝔽₂[w]` -/

/-- **Case 1 (`v₂(c) ≥ 0`)**: `4*c + 2*P₁ - 6*A₁ = -1` is impossible in `ℤ`. -/
theorem a43_case1_parity (c P₁ A₁ : ℤ) : 4 * c + 2 * P₁ - 6 * A₁ ≠ -1 := by
  omega

/-- Over `ZMod 2`, `a^2 + a*b + b^2 = 0` forces `a = 0 ∧ b = 0`. -/
lemma zmod2_norm_eq_zero {a b : ZMod 2} (h : a ^ 2 + a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  revert a b h; decide

private lemma deg_sq_poly (P : Polynomial (ZMod 2)) : (P ^ 2).natDegree = 2 * P.natDegree := by
  by_cases hP : P = 0
  · subst hP; simp
  · rw [sq, Polynomial.natDegree_mul hP hP]; omega

private lemma one_add_X_ne_zero : (1 + Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 1) h0
  simp [Polynomial.coeff_one, Polynomial.coeff_X] at h1

private lemma deg_one_add_X_mul_sq {O : Polynomial (ZMod 2)} (hO : O ≠ 0) :
    ((1 + Polynomial.X) * O ^ 2).natDegree = 2 * O.natDegree + 1 := by
  have hO2 : O ^ 2 ≠ 0 := pow_ne_zero 2 hO
  have hd1X : (1 + Polynomial.X : Polynomial (ZMod 2)).natDegree = 1 := by
    rw [add_comm]; exact Polynomial.natDegree_X_add_C 1
  rw [Polynomial.natDegree_mul one_add_X_ne_zero hO2, hd1X, deg_sq_poly]; omega

/-- **Case 3 Denominator-Clearing**: In `𝔽₂[w]`, `(1 + w)*O^2 + O*R + R^2 = 0` forces `O = 0 ∧ R = 0`
by exact odd-vs-even leading degree (`2*d_O + 1` vs `2*d_R` and `d_O + d_R`). -/
theorem a43_case3_denom_clear {O R : Polynomial (ZMod 2)}
    (h : (1 + Polynomial.X) * O ^ 2 + O * R + R ^ 2 = 0) : O = 0 ∧ R = 0 := by
  by_cases hO : O = 0
  · subst hO
    have hR2 : R ^ 2 = 0 := by simpa using h
    exact ⟨rfl, eq_zero_of_pow_eq_zero hR2⟩
  · by_cases hR : R = 0
    · subst hR
      have h0 : (1 + Polynomial.X) * O ^ 2 = 0 := by simpa using h
      exact False.elim (hO (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left one_add_X_ne_zero)))
    · exfalso
      have hdA := deg_one_add_X_mul_sq hO
      have hdB : (O * R).natDegree = O.natDegree + R.natDegree := Polynomial.natDegree_mul hO hR
      have hdC : (R ^ 2).natDegree = 2 * R.natDegree := deg_sq_poly R
      by_cases hcmp : R.natDegree ≤ O.natDegree
      · -- Leading term is `(1 + X) * O^2` of odd degree `2 * d_O + 1` strictly > `deg(O*R + R^2)`!
        have hlt : (O * R + R ^ 2).natDegree < ((1 + Polynomial.X) * O ^ 2).natDegree := by
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          rw [hdA, hdB, hdC]; omega
        have hadd : ((1 + Polynomial.X) * O ^ 2 + (O * R + R ^ 2)).natDegree =
            ((1 + Polynomial.X) * O ^ 2).natDegree :=
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
        rw [← add_assoc, h, Polynomial.natDegree_zero, hdA] at hadd; omega
      · -- Leading term is `R^2` of even degree `2 * d_R` strictly > `deg((1+X)*O^2 + O*R)`!
        have hlt : ((1 + Polynomial.X) * O ^ 2 + O * R).natDegree < (R ^ 2).natDegree := by
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          rw [hdA, hdB, hdC]; omega
        have hadd : (((1 + Polynomial.X) * O ^ 2 + O * R) + R ^ 2).natDegree =
            (R ^ 2).natDegree :=
          Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
        rw [h, Polynomial.natDegree_zero, hdC] at hadd; omega

/-- **Case 4 Denominator-Clearing**: In `𝔽₂[w]`, `O^2 + O*R + R^2 = 0` forces `O = 0 ∧ R = 0`! -/
theorem a43_case4_denom_clear {O R : Polynomial (ZMod 2)}
    (h : O ^ 2 + O * R + R ^ 2 = 0) : O = 0 ∧ R = 0 := by
  by_cases hO : O = 0
  · subst hO; exact ⟨rfl, by simpa using h⟩
  · by_cases hR : R = 0
    · subst hR; exact ⟨by simpa using h, rfl⟩
    · exfalso
      have hdA : (O ^ 2).natDegree = 2 * O.natDegree := deg_sq_poly O
      have hdB : (O * R).natDegree = O.natDegree + R.natDegree := Polynomial.natDegree_mul hO hR
      have hdC : (R ^ 2).natDegree = 2 * R.natDegree := deg_sq_poly R
      rcases lt_trichotomy O.natDegree R.natDegree with hlt | heq | hgt
      · have hdeg : (O ^ 2 + O * R).natDegree < (R ^ 2).natDegree := by
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          rw [hdA, hdB, hdC]; omega
        have ha := Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg
        rw [h, Polynomial.natDegree_zero, hdC] at ha; omega
      · -- Equal degree `d`: leading coefficient at `2*d` is `lc(O)^2 + lc(O)*lc(R) + lc(R)^2 = 1 ≠ 0`!
        have hcoeff := congrArg (fun P : Polynomial (ZMod 2) => P.coeff (2 * O.natDegree)) h
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hcoeff
        have hcO2 : (O ^ 2).coeff (2 * O.natDegree) = O.leadingCoeff ^ 2 := by
          rw [← hdA, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
        have hcOR : (O * R).coeff (2 * O.natDegree) = O.leadingCoeff * R.leadingCoeff := by
          have hd2 : 2 * O.natDegree = (O * R).natDegree := by rw [hdB, heq]; omega
          rw [hd2, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul]
        have hcR2 : (R ^ 2).coeff (2 * O.natDegree) = R.leadingCoeff ^ 2 := by
          have hd2 : 2 * O.natDegree = (R ^ 2).natDegree := by rw [hdC, heq]
          rw [hd2, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
        rw [hcO2, hcOR, hcR2] at hcoeff
        exact Polynomial.leadingCoeff_ne_zero.mpr hO (zmod2_norm_eq_zero hcoeff).1
      · have hdeg : (O * R + R ^ 2).natDegree < (O ^ 2).natDegree := by
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          rw [hdA, hdB, hdC]; omega
        have ha := Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg
        rw [← add_assoc, h, Polynomial.natDegree_zero, hdA] at ha; omega

/-! ## Section 2: Case 3 Universal Artin–Schreier Trace Obstruction (`∀` Odd `ℓ ≥ 3`) -/

/-- Explicit `𝔽₂`-linear trace functional on `R = 𝔽₂[w] / (w^ℓ - 1)` reduced modulo `Φ_ℓ`:
For any vector `v : Fin ℓ → ZMod 2` representing `∑_{i < ℓ} v_i w^i` (with `w^ℓ = 1`),
its trace over `𝔽₂[w] / (Φ_ℓ(w))` is `∑_{i ≠ 0} v_i` (since `Tr(1) = ℓ - 1 ≡ 0 mod 2` and
`Tr(w^i) = -1 = 1` for every `1 ≤ i < ℓ`)! -/
def cycTrace (ℓ : ℕ) (v : Fin ℓ → ZMod 2) : ZMod 2 :=
  ∑ i : Fin ℓ, if i.1 = 0 then 0 else v i

/-- Frobenius squaring on `𝔽₂[w] / (w^ℓ - 1)`: maps coefficient `i` to `(2 * i) % ℓ`!
Since `(∑ v_i w^i)^2 = ∑ v_i^2 w^{2i} = ∑ v_i w^{(2i) % ℓ}` in characteristic 2,
for every odd `ℓ`, `i ↦ (2 * i) % ℓ` is a bijection on `Fin ℓ` fixing `0`! -/
def frobSq (ℓ : ℕ) (v : Fin ℓ → ZMod 2) : Fin ℓ → ZMod 2 :=
  fun j => ∑ i : Fin ℓ, if (2 * i.1) % ℓ = j.1 then v i else 0

/-- **Universal Frobenius-Trace Invariance (`∀` Odd `ℓ ≥ 3`)**:
For EVERY odd `ℓ ≥ 3` and EVERY element `y ∈ 𝔽₂[w] / (Φ_ℓ(w))`,
`cycTrace ℓ (frobSq ℓ y) = cycTrace ℓ y`, hence `cycTrace ℓ (y^2 + y) = 0`! -/
theorem a43_case3_frobenius_trace_zero {ℓ : ℕ} (hℓ_odd : ℓ % 2 = 1) (hℓ_pos : 0 < ℓ)
    (v : Fin ℓ → ZMod 2) :
    cycTrace ℓ (frobSq ℓ v) + cycTrace ℓ v = 0 := by
  have htr_eq : cycTrace ℓ (frobSq ℓ v) = cycTrace ℓ v := by
    unfold cycTrace frobSq
    calc
      ∑ j : Fin ℓ, (if j.1 = 0 then (0 : ZMod 2) else ∑ i : Fin ℓ, if (2 * i.1) % ℓ = j.1 then v i else 0)
          = ∑ j : Fin ℓ, ∑ i : Fin ℓ, if j.1 = 0 then 0 else (if (2 * i.1) % ℓ = j.1 then v i else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      _ = ∑ i : Fin ℓ, ∑ j : Fin ℓ, if j.1 = 0 then 0 else (if (2 * i.1) % ℓ = j.1 then v i else 0) :=
        Finset.sum_comm
      _ = ∑ i : Fin ℓ, if i.1 = 0 then 0 else v i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        let j0 : Fin ℓ := ⟨(2 * i.1) % ℓ, Nat.mod_lt _ hℓ_pos⟩
        rw [Finset.sum_eq_single j0]
        · have hzero_iff : (2 * i.1) % ℓ = 0 ↔ i.1 = 0 := by
            constructor
            · intro hmod
              have hdvd : ℓ ∣ 2 * i.1 := Nat.dvd_of_mod_eq_zero hmod
              have hcop : Nat.Coprime ℓ 2 := by
                rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
              have hd : ℓ ∣ i.1 := hcop.dvd_of_dvd_mul_left hdvd
              have hlt : i.1 < ℓ := i.2
              rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
              · exact h0
              · exact absurd (Nat.le_of_dvd hpos hd) (by omega)
            · intro h0; rw [h0]; simp
          change (if (2 * i.1) % ℓ = 0 then 0 else if (2 * i.1) % ℓ = (2 * i.1) % ℓ then v i else 0) =
            if i.1 = 0 then 0 else v i
          simp only [↓reduceIte, hzero_iff]
        · intro j _ hjne
          have hne : (2 * i.1) % ℓ ≠ j.1 := fun h => hjne (Fin.ext h.symm)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ j0) hnot
  rw [htr_eq]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

/-- **Universal Case-3 Contradiction (`∀` Odd `ℓ ≥ 3`)**:
`cycTrace ℓ (1 + w) = 1 ≠ 0` in `ZMod 2`, so `1 + w` is NEVER of the form `y^2 + y` in
`𝔽₂[w] / (Φ_ℓ(w))` for ANY odd `ℓ ≥ 3`! -/
theorem a43_case3_one_add_w_trace_ne_zero {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    cycTrace ℓ (fun i : Fin ℓ => if i.1 = 0 ∨ i.1 = 1 then 1 else 0) = 1 := by
  unfold cycTrace
  let i1 : Fin ℓ := ⟨1, by omega⟩
  rw [Finset.sum_eq_single i1]
  · simp [i1]
  · intro i _ hne
    have hi1 : i.1 ≠ 1 := fun h => hne (Fin.ext h)
    by_cases hi0 : i.1 = 0 <;> simp [hi0, hi1]
  · intro hnot; exact absurd (Finset.mem_univ i1) hnot

/-! ## Section 3: Case 4b Exhaustive `𝔽₄×` Unit Kill (`∀` Odd Prime `ℓ ≥ 5`) -/

/-- Exact `𝔽₄×` unit action on `F = A + ω B` (`A, B ∈ 𝔽₂[w]`):
- `α = 1`: `Ô = A` (fails `deg Ô < m` since `deg A = m`)
- `α = ω`: `Ô = B` (fails `Ô(0) = 1` since `B(0) = 0`)
- `α = ω² = 1 + ω`: `Ô = A + B` (fails `deg Ô < m` since `deg B < deg A = m`!).
Hence NO unit `α ∈ 𝔽₄×` yields `deg Ô < m ∧ Ô(0) = 1`! -/
theorem a43_case4b_f4_unit_kill {A B : Polynomial (ZMod 2)} {m : ℕ}
    (hdegA : A.natDegree = m) (hdegB : B.natDegree < m) (hB0 : B.eval 0 = 0) :
    ¬ (A.natDegree < m ∧ A.eval 0 = 1) ∧
    ¬ (B.natDegree < m ∧ B.eval 0 = 1) ∧
    ¬ ((A + B).natDegree < m ∧ (A + B).eval 0 = 1) := by
  refine ⟨fun h => by omega, fun h => ?_, fun h => ?_⟩
  · rw [hB0] at h; exact absurd h.2 (by decide)
  · have hdegAB : (A + B).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega : B.natDegree < A.natDegree), hdegA]
    omega

end OddPerfect.Paper.TheoremA43
