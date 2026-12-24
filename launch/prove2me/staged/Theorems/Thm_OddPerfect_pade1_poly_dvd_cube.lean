import Mathlib.Algebra.Polynomial.Basic

namespace OddPerfect

theorem pade1_poly_dvd_cube (d : ℕ) (hd : 1 ≤ d) :
    (Polynomial.X : Polynomial ℤ) ^ 3 ∣
      (((d : Polynomial ℤ) + 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d -
      (1 - Polynomial.X) ^ 2 * (((d : Polynomial ℤ) - 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d := by
  sorry

end OddPerfect
