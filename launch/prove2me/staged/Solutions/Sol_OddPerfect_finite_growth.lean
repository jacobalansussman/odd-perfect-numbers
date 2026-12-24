import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

theorem solution {E : ℕ → ℚ} {rate b : ℚ} (n : ℕ)
    (hrate : 1 < rate)
    (hstep : ∀ j < n, rate * E j - b ≤ E (j + 1)) :
    rate ^ n * ((rate - 1) * E 0 - b) ≤ (rate - 1) * E n - b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have h₁ := mul_le_mul_of_nonneg_left prev (show 0 ≤ rate by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (hstep n (Nat.lt_succ_self n))
      (show 0 ≤ rate - 1 by linarith)
    rw [pow_succ]
    linarith only [h₁, h₂]
