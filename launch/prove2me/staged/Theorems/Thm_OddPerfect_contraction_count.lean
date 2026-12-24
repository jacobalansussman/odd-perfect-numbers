import Mathlib.Algebra.Ring.Basic

namespace OddPerfect

theorem contraction_count {k c e x z B L V M D : ℕ}
    (hQ : e + x ≤ 1) (hz : z ≤ 1)
    (hB : B + 2 ≤ 2 * c + e) (hL : L + 2 ≤ 2 * c + e)
    (hV : V = B + L + e + x + z)
    (hEuler : M + D + 1 = V + c)
    (hdirect : L + e + z ≤ D)
    (hinterior : k ≤ V + 10 * M) :
    V + 2 ≤ 4 * c + 2 * e ∧ M + 2 ≤ 3 * c ∧ k + 22 ≤ 34 * c + 2 * e := by
  sorry

end OddPerfect
