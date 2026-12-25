import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Theorems.Thm_OddPerfect_prime_graph_page6_j1_impossible
import Theorems.Thm_OddPerfect_lr_predecessor_obstruction
import Theorems.Thm_OddPerfect_pade1_poly_dvd_cube
import Theorems.Thm_OddPerfect_pade2_poly_dvd_fifth
import Theorems.Thm_OddPerfect_independent_set_count
import Theorems.Thm_OddPerfect_contraction_count
import Theorems.Thm_OddPerfect_finite_growth
import Theorems.Thm_OddPerfect_phiG_deriv_bezout

open scoped BigOperators

theorem solution
    {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (P : R) (d : ℕ) (hd : 1 ≤ d) :
    (∀ {v z t b n_b r : ℕ},
      5 ≤ v → 3 ≤ z → Nat.Prime t →
      (∑ i ∈ Finset.range v, z ^ i = v * t) →
      ((t ^ 2 : ℤ) ∣ (z : ℤ) * (b : ℤ) ^ r - (1 + (t : ℤ))) →
      v ∣ n_b → ((t ^ 2 : ℤ) ∣ (b : ℤ) ^ n_b - 1) → ¬ t ∣ n_b → False) ∧
    (∀ {w m L b D : ℕ} {Z x C : ℤ},
      Nat.Prime w → ¬ w ∣ m →
      ((w : ℤ) ^ 2 ∣ Z ^ m - 1) →
      x ^ L = 1 + C * (w : ℤ) →
      ((w : ℤ) ^ 2 ∣ Z * x ^ b - (1 + (w : ℤ))) →
      (D : ℤ) = (b : ℤ) * C - (L : ℤ) → 0 < D → D < w → False) ∧
    ((Polynomial.X : Polynomial ℤ) ^ 3 ∣
      (((d : Polynomial ℤ) + 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d -
      (1 - Polynomial.X) ^ 2 * (((d : Polynomial ℤ) - 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d) ∧
    ((Polynomial.X : Polynomial ℤ) ^ 5 ∣
      (((d : Polynomial ℤ) + 1) * ((d : Polynomial ℤ) + 2) * Polynomial.X ^ 2
        - 6 * (d : Polynomial ℤ) * ((d : Polynomial ℤ) + 1) * Polynomial.X + 6 * (d : Polynomial ℤ) ^ 2) ^ d -
      (1 - Polynomial.X) ^ 2 * (((d : Polynomial ℤ) - 1) * ((d : Polynomial ℤ) - 2) * Polynomial.X ^ 2
        - 6 * (d : Polynomial ℤ) * ((d : Polynomial ℤ) - 1) * Polynomial.X + 6 * (d : Polynomial ℤ) ^ 2) ^ d) ∧
    (∀ {k c r s B L e x T X U : ℕ},
      k + c = s + r + 1 → k = X + U → X = B + L + e + x + T →
      e + x ≤ 1 → B + 2 ≤ 2 * c + L + e → L + T + e + L ≤ 2 * r → 2 * U ≤ s →
      k + 3 ≤ 5 * c + 3 * r ∧ 6 * k ≤ 5 * s + 8 * r + 2) ∧
    (∀ {k c e x z B L V M D : ℕ},
      e + x ≤ 1 → z ≤ 1 → B + 2 ≤ 2 * c + e → L + 2 ≤ 2 * c + e →
      V = B + L + e + x + z → M + D + 1 = V + c → L + e + z ≤ D → k ≤ V + 10 * M →
      V + 2 ≤ 4 * c + 2 * e ∧ M + 2 ≤ 3 * c ∧ k + 22 ≤ 34 * c + 2 * e) ∧
    (∀ {E : ℕ → ℚ} {rate b : ℚ} (m : ℕ),
      1 < rate → (∀ j < m, rate * E j - b ≤ E (j + 1)) →
      rate ^ m * ((rate - 1) * E 0 - b) ≤ (rate - 1) * E m - b) ∧
    (((n : R) - ((n - 1 : ℕ) : R) * P) * (∑ j ∈ Finset.range n, P ^ j) +
      (P ^ 2 - P) * (∑ j ∈ Finset.range n, (j : R) * P ^ (j - 1)) = (n : R)) :=
  ⟨fun hv hz ht hGv hSt hvb hb hndvd =>
      OddPerfect.prime_graph_page6_j1_impossible hv hz ht hGv hSt hvb hb hndvd,
   fun hw hn hZ hx hS hD hpos hsmall =>
      OddPerfect.lr_predecessor_obstruction hw hn hZ hx hS hD hpos hsmall,
   OddPerfect.pade1_poly_dvd_cube d hd,
   OddPerfect.pade2_poly_dvd_fifth d hd,
   fun h1 h2 h3 h4 h5 h6 h7 => OddPerfect.independent_set_count h1 h2 h3 h4 h5 h6 h7,
   fun h1 h2 h3 h4 h5 h6 h7 h8 => OddPerfect.contraction_count h1 h2 h3 h4 h5 h6 h7 h8,
   fun m hr hs => OddPerfect.finite_growth m hr hs,
   OddPerfect.phiG_deriv_bezout hn P⟩
