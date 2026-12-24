import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Theorem A19 Algebraic Derivation-Residue Core, Theorem A7 Hensel-Pell Reduction, and Mod-3 Laws
Unconditional algebraic kernel (`OddPerfect.Paper.A19Core`):
1. Universal A19 Derivation Core (`RingDeriv R`, covering both `ℚ[t]` and Pell-unit conics):
   `phiG_deriv_bezout`, `a19_sq_dvd_phiG_implies_dvd_deriv`, `a19_residue_inverse_congruence`,
   `a19_prime_orbit_residue_sum_nonzero`.
2. Theorem A7 Hensel-Pell Reduction: `a7_hensel_pell_identity`, `a7_square_discriminant_impossible`,
   `a7_delta_not_square`.
3. Unconditional Mod-3 Cyclotomic Obstructions: `phi3_mod3_exact`, `phi_odd_at_two_mod3`,
   `phi5_at_one_mod3_not_sq`.
-/

open scoped BigOperators
namespace OddPerfect.Paper.A19Core

/-! ### Section 1: Universal Theorem A19 Derivation & Residue Core -/

structure RingDeriv (R : Type*) [CommRing R] where
  D : R → R
  map_add : ∀ a b, D (a + b) = D a + D b
  map_mul : ∀ a b, D (a * b) = D a * b + a * D b
  map_one : D 1 = 0

lemma RingDeriv.map_zero {R : Type*} [CommRing R] (δ : RingDeriv R) : δ.D 0 = 0 := by
  have h := δ.map_add 0 0; rw [add_zero] at h
  exact add_left_cancel (show δ.D 0 + δ.D 0 = δ.D 0 + 0 by rw [add_zero]; exact h.symm)

lemma RingDeriv.map_sum {R ι : Type*} [CommRing R] (δ : RingDeriv R) (s : Finset ι) (f : ι → R) :
    δ.D (∑ i ∈ s, f i) = ∑ i ∈ s, δ.D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [δ.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, δ.map_add, ih, Finset.sum_insert ha]

lemma RingDeriv.map_pow {R : Type*} [CommRing R] (δ : RingDeriv R) (a : R) :
    ∀ n : ℕ, δ.D (a ^ n) = (n : R) * a ^ (n - 1) * δ.D a
  | 0 => by simp [δ.map_one]
  | 1 => by simp
  | n + 2 => by
      have ih := δ.map_pow a (n + 1)
      rw [pow_succ, δ.map_mul, ih]
      rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, pow_succ]
      push_cast; ring

def phiG {R : Type*} [CommRing R] (n : ℕ) (x : R) : R := ∑ j ∈ Finset.range n, x ^ j
def phiG' {R : Type*} [CommRing R] (n : ℕ) (x : R) : R := ∑ j ∈ Finset.range n, (j : R) * x ^ (j - 1)

lemma RingDeriv.map_phiG {R : Type*} [CommRing R] (δ : RingDeriv R) (n : ℕ) (P : R) :
    δ.D (phiG n P) = phiG' n P * δ.D P := by
  unfold phiG phiG'; rw [δ.map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => δ.map_pow P j

lemma phiG_mul_sub_one {R : Type*} [CommRing R] (n : ℕ) (P : R) :
    (P - 1) * phiG n P = P ^ n - 1 := by
  induction n with
  | zero => simp [phiG]
  | succ k ih =>
      have h : phiG (k + 1) P = phiG k P + P ^ k := by unfold phiG; rw [Finset.sum_range_succ]
      rw [h, mul_add, ih, pow_succ]; ring

lemma phiG_deriv_linear_rel {R : Type*} [CommRing R] (n : ℕ) (P : R) :
    phiG n P + (P - 1) * phiG' n P = (n : R) * P ^ (n - 1) := by
  induction n with
  | zero => simp [phiG, phiG']
  | succ k ih =>
      have h1 : phiG (k + 1) P = phiG k P + P ^ k := by unfold phiG; rw [Finset.sum_range_succ]
      have h2 : phiG' (k + 1) P = phiG' k P + (k : R) * P ^ (k - 1) := by
        unfold phiG'; rw [Finset.sum_range_succ]
      rw [h1, h2]
      cases k with
      | zero => simp [phiG, phiG']
      | succ m =>
          have hid : phiG (m + 1) P + P ^ (m + 1) + (P - 1) * (phiG' (m + 1) P + ((m + 1 : ℕ) : R) * P ^ m) =
              (phiG (m + 1) P + (P - 1) * phiG' (m + 1) P) + P ^ (m + 1) +
              (P - 1) * (((m + 1 : ℕ) : R) * P ^ m) := by ring
          simp only [Nat.add_sub_cancel] at ih ⊢
          rw [hid, ih, pow_succ]; push_cast; ring

/-- Universal Bézout Separability Identity for every `n ≥ 1`:
    `(n - (n - 1)*P) * Φ_n(P) + (P^2 - P) * Φ'_n(P) = n`. -/
theorem phiG_deriv_bezout {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (P : R) :
    ((n : R) - ((n - 1 : ℕ) : R) * P) * phiG n P + (P ^ 2 - P) * phiG' n P = (n : R) := by
  have h1 := phiG_mul_sub_one n P
  have h2 := phiG_deriv_linear_rel n P
  have hPn : P * P ^ (n - 1) = P ^ n := by
    cases n with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ']
  have hcast : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
    cases n with
    | zero => omega
    | succ m => simp
  rw [hcast]
  linear_combination P * h2 - (n : R) * h1 + (n : R) * hPn

/-- Theorem A19 Derivative-Divisibility Core (all `n ≥ 1`, all `RingDeriv R`):
    If `n` is a unit in `R` and `Q^2 ∣ Φ_n(P)`, then `Q ∣ D P`. -/
theorem a19_sq_dvd_phiG_implies_dvd_deriv {R : Type*} [CommRing R] (δ : RingDeriv R)
    {n : ℕ} (hn : 1 ≤ n) {u : R} (hu : (n : R) * u = 1) {P Q : R}
    (hsq : Q ^ 2 ∣ phiG n P) : Q ∣ δ.D P := by
  rcases hsq with ⟨H, hH⟩
  have hQ_phi : Q ∣ phiG n P := ⟨Q * H, by rw [hH]; ring⟩
  have hD : δ.D (phiG n P) = Q * (2 * δ.D Q * H + Q * δ.D H) := by
    rw [hH, δ.map_mul, δ.map_pow Q 2]
    simp only [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]; ring
  have hQ_prod : Q ∣ phiG' n P * δ.D P := by rw [← δ.map_phiG n P, hD]; exact dvd_mul_right Q _
  have hbez := phiG_deriv_bezout hn P
  have hDP : δ.D P = u * (((n : R) - ((n - 1 : ℕ) : R) * P) * phiG n P * δ.D P +
      (P ^ 2 - P) * (phiG' n P * δ.D P)) := by
    linear_combination -δ.D P * hu - u * δ.D P * hbez
  rw [hDP]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ_phi _) _)
    (dvd_mul_of_dvd_right hQ_prod _)) u

/-- Theorem A19 Algebraic Inverse & Residue Congruence:
    `P ∣ Φ_{ℓ+1}(Q)` and `DP = Q * Res` implies `S := -Φ_ℓ(Q)` satisfies `P ∣ Q*S - 1`, `P ∣ S - Q^ℓ`, `P ∣ DP*S - Res`. -/
theorem a19_residue_inverse_congruence {R : Type*} [CommRing R] {ℓ : ℕ} {P Q DP Res : R}
    (hP : P ∣ phiG (ℓ + 1) Q) (hDP : DP = Q * Res) :
    let S := -phiG ℓ Q
    (P ∣ Q * S - 1) ∧ (P ∣ S - Q ^ ℓ) ∧ (P ∣ DP * S - Res) := by
  intro S
  have hstep : phiG (ℓ + 1) Q = Q * phiG ℓ Q + 1 := by
    unfold phiG; rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  have hstep2 : phiG (ℓ + 1) Q = phiG ℓ Q + Q ^ ℓ := by unfold phiG; rw [Finset.sum_range_succ]
  have h1 : P ∣ Q * S - 1 := by
    rw [show Q * S - 1 = -phiG (ℓ + 1) Q by dsimp [S]; linear_combination hstep]; exact dvd_neg.mpr hP
  have h2 : P ∣ S - Q ^ ℓ := by
    rw [show S - Q ^ ℓ = -phiG (ℓ + 1) Q by dsimp [S]; linear_combination hstep2]; exact dvd_neg.mpr hP
  have h3 : P ∣ DP * S - Res := by
    rw [hDP, show Q * Res * S - Res = Res * (Q * S - 1) by ring]; exact dvd_mul_of_dvd_right h1 Res
  exact ⟨h1, h2, h3⟩

/-- Theorem A19 Residue Sum Non-Vanishing (`μ(m + 1) = -1` for prime `m + 1`). -/
theorem a19_prime_orbit_residue_sum_nonzero {R : Type*} [CommRing R] {m : ℕ}
    {ζ : R} (hζ : phiG (m + 1) ζ = 0) (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range m, ζ ^ (j + 1)) = -1 ∧ (-(k : ℚ)) ≠ 0 := by
  constructor
  · have hsplit : phiG (m + 1) ζ = (∑ j ∈ Finset.range m, ζ ^ (j + 1)) + 1 := by
      unfold phiG; rw [Finset.sum_range_succ', pow_zero]
    linear_combination hζ - hsplit
  · intro h; have hk0 : (k : ℚ) = 0 := by linarith only [h]
    exact absurd (Nat.cast_eq_zero.mp hk0) (by omega)

/-! ### Section 2: Theorem A7 Hensel-Pell Reduction & Zero-Solution at `k = s + 1` -/

theorem a7_hensel_pell_identity (r q s k : ℤ)
    (hF : 2 * r ^ 2 + (2 * s + 1) * r * q - k * q ^ 2 + 2 * r + (s + 2) * q + 2 = 0) :
    let Δ := (2 * s + 1) ^ 2 + 8 * k
    let U := Δ * q - 6
    let X := 4 * r + (2 * s + 1) * q + 2
    U ^ 2 - Δ * X ^ 2 = 12 * (Δ + 3) := by
  intro Δ U X
  have hid : U ^ 2 - Δ * X ^ 2 - 12 * (Δ + 3) =
      -8 * Δ * (2 * r ^ 2 + (2 * s + 1) * r * q - k * q ^ 2 + 2 * r + (s + 2) * q + 2) := by
    dsimp [Δ, U, X]; ring
  rw [hF, mul_zero] at hid; linarith only [hid]

theorem a7_square_discriminant_impossible (r q s : ℤ) (hr : 1 ≤ r) (hq : 7 ≤ q) (hs : 0 ≤ s) :
    2 * r ^ 2 + (2 * s + 1) * r * q - (s + 1) * q ^ 2 + 2 * r + (s + 2) * q + 2 ≠ 0 := by
  intro hF
  set fac1 := (2 * s + 3) * (2 * r - q) + (2 * s + 6)
  set fac2 := (2 * s + 3) * (r + (s + 1) * q) + s
  have hid : (2 * s + 3) ^ 2 *
      (2 * r ^ 2 + (2 * s + 1) * r * q - (s + 1) * q ^ 2 + 2 * r + (s + 2) * q + 2) =
      fac1 * fac2 + 6 * (s ^ 2 + 3 * s + 3) := by dsimp [fac1, fac2]; ring
  rw [hF, mul_zero] at hid
  have hfac2_gt : 6 * (s ^ 2 + 3 * s + 3) < fac2 := by
    have hq_lb : 1 + 7 * (s + 1) ≤ r + (s + 1) * q := by nlinarith
    have hmul : (2 * s + 3) * (1 + 7 * (s + 1)) + s ≤ fac2 := by dsimp [fac2]; nlinarith
    nlinarith
  have hpos : 0 < 6 * (s ^ 2 + 3 * s + 3) := by nlinarith
  have hfac1_neg : fac1 ≤ -1 := by
    by_contra h; have hge : 0 ≤ fac1 := by omega
    have hprod : 0 ≤ fac1 * fac2 := by nlinarith
    linarith only [hid, hprod, hpos]
  have hle : fac1 * fac2 ≤ -fac2 := by nlinarith
  linarith only [hid, hfac2_gt, hle]

theorem a7_delta_not_square (s k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * s + 2) (hne : k ≠ s + 1)
    (m : ℕ) : (2 * s + 1) ^ 2 + 8 * k ≠ m ^ 2 := by
  intro hm
  have hm_gt : 2 * s + 1 < m := by nlinarith
  have hm_lt : m < 2 * s + 5 := by nlinarith
  have hodd : m % 2 = 1 := by
    by_contra hev
    have hm2 : m = 2 * (m / 2) := by omega
    rw [hm2] at hm
    have hs : (2 * s + 1) ^ 2 + 8 * k = 2 * (2 * s ^ 2 + 2 * s + 4 * k) + 1 := by ring
    have he : (2 * (m / 2)) ^ 2 = 2 * (2 * (m / 2) ^ 2) := by ring
    omega
  have hm_eq : m = 2 * s + 3 := by omega
  rw [hm_eq] at hm
  exact hne (by nlinarith)

/-! ### Section 3: Unconditional Mod-3 Cyclotomic Obstructions -/

theorem phi3_mod3_exact (p : ℕ) :
    (p % 3 = 1 → 3 ∣ p ^ 2 + p + 1 ∧ ¬ (9 ∣ p ^ 2 + p + 1)) ∧
    (p % 3 ≠ 1 → (p ^ 2 + p + 1) % 3 = 1) := by
  have hdiv : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
  constructor
  · intro h1; rw [hdiv, h1]
    exact ⟨⟨3 * (p / 3) ^ 2 + 3 * (p / 3) + 1, by ring⟩, fun ⟨t, ht⟩ => by ring_nf at ht; omega⟩
  · intro hne; rcases (show p % 3 = 0 ∨ p % 3 = 2 by omega) with h0 | h2
    · rw [hdiv, h0]; ring_nf; omega
    · rw [hdiv, h2]; ring_nf; omega

theorem phi_odd_at_two_mod3 (q : ℕ) (hq : q % 3 = 2) :
    ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k + 1), q ^ j) % 3 = 1
  | 0 => by simp
  | k + 1 => by
      have ih := phi_odd_at_two_mod3 q hq k
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have hq2 : q ^ 2 % 3 = 1 := by
        have hdiv : q = 3 * (q / 3) + 2 := by omega
        rw [hdiv]; ring_nf; omega
      have hpow_even : ∀ m : ℕ, (q ^ (2 * m)) % 3 = 1 := fun m => by
        induction m with
        | zero => simp
        | succ r ihr => rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, Nat.mul_mod, ihr, hq2]
      have h1 : q ^ (2 * k + 1) % 3 = 2 := by rw [pow_succ, Nat.mul_mod, hpow_even k, hq]
      have h2 : q ^ (2 * k + 2) % 3 = 1 := by
        simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hpow_even (k + 1)
      omega

theorem phi5_at_one_mod3_not_sq (q : ℕ) (hq : q % 3 = 1) :
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 3 = 2 ∧
    ∀ m : ℕ, q ^ 4 + q ^ 3 + q ^ 2 + q + 1 ≠ m ^ 2 := by
  have hdiv : q = 3 * (q / 3) + 1 := by omega
  have hmod : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 3 = 2 := by rw [hdiv]; ring_nf; omega
  refine ⟨hmod, fun m hm => ?_⟩
  have hm_div : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
  have hsq : m ^ 2 % 3 ≠ 2 := by
    rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h0 | h1 | h2
    · rw [hm_div, h0]; ring_nf; omega
    · rw [hm_div, h1]; ring_nf; omega
    · rw [hm_div, h2]; ring_nf; omega
  omega

end OddPerfect.Paper.A19Core
