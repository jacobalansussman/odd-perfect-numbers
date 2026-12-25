import Mathlib.Data.Rat.Lemmas

namespace OddPerfect

theorem finite_growth {E : ℕ → ℚ} {rate b : ℚ} (n : ℕ)
    (hrate : 1 < rate)
    (hstep : ∀ j < n, rate * E j - b ≤ E (j + 1)) :
    rate ^ n * ((rate - 1) * E 0 - b) ≤ (rate - 1) * E n - b := by
  sorry

end OddPerfect
