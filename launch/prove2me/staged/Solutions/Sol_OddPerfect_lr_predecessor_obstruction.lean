import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

private lemma one_add_mul_pow_sub_dvd_sq (c t : ℤ) (k : ℕ) :
    t ^ 2 ∣ (1 + c * t) ^ k - (1 + (k : ℤ) * c * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * (1 + c * t) + (k : ℤ) * c ^ 2, ?_⟩
    push_cast; linear_combination (1 + c * t) * hq

private lemma dvd_pow_sub_one {a m : ℤ} (h : m ∣ a - 1) (r : ℕ) : m ∣ a ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨q1, hq1⟩ := h; obtain ⟨q2, hq2⟩ := ih
    refine ⟨a * q2 + q1, by linear_combination a * hq2 + hq1⟩

private lemma dvd_pow_sub_pow {a b m : ℤ} (h : m ∣ a - b) (k : ℕ) : m ∣ a ^ k - b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q1, hq1⟩ := h; obtain ⟨q2, hq2⟩ := ih
    refine ⟨a * q2 + b ^ k * q1, by linear_combination a * hq2 + b ^ k * hq1⟩

theorem solution {w n L b D : ℕ} {Z x C : ℤ}
    (hw : Nat.Prime w) (hn : ¬ w ∣ n)
    (hZ : (w : ℤ) ^ 2 ∣ Z ^ n - 1)
    (hx : x ^ L = 1 + C * (w : ℤ))
    (hS : (w : ℤ) ^ 2 ∣ Z * x ^ b - (1 + (w : ℤ)))
    (hD : (D : ℤ) = (b : ℤ) * C - (L : ℤ))
    (hpos : 0 < D) (hsmall : D < w) : False := by
  have ha := dvd_pow_sub_pow hS (n * L)
  have hb : (w : ℤ) ^ 2 ∣ (1 + (w : ℤ)) ^ (n * L) -
      (1 + ((n * L : ℕ) : ℤ) * (w : ℤ)) := by
    simpa only [one_mul, mul_one] using one_add_mul_pow_sub_dvd_sq 1 (w : ℤ) (n * L)
  have hc : (w : ℤ) ^ 2 ∣ (x ^ L) ^ (b * n) -
      (1 + ((b * n : ℕ) : ℤ) * C * (w : ℤ)) := by
    rw [hx]
    exact one_add_mul_pow_sub_dvd_sq _ _ _
  have hd := dvd_pow_sub_one hZ L
  have hp : (Z * x ^ b) ^ (n * L) = (Z ^ n) ^ L * (x ^ L) ^ (b * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [show b * (n * L) = L * (b * n) by ring]
  rw [hp] at ha
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk⟩ := hc
  obtain ⟨m, hm⟩ := hd
  have hmul : ((n * D : ℕ) : ℤ) * (w : ℤ) =
      ((w : ℤ) * (i + j - k - (x ^ L) ^ (b * n) * m)) * (w : ℤ) := by
    push_cast at hj hk ⊢
    rw [hD]
    linear_combination hi + hj - hk - (x ^ L) ^ (b * n) * hm
  have hwdiv : (w : ℤ) ∣ ((n * D : ℕ) : ℤ) :=
    ⟨_, mul_right_cancel₀ (Int.natCast_ne_zero.mpr hw.ne_zero) hmul⟩
  have hwD := (hw.dvd_mul.mp (Int.natCast_dvd_natCast.mp hwdiv)).resolve_left hn
  exact (not_le_of_gt hsmall) (Nat.le_of_dvd hpos hwD)
