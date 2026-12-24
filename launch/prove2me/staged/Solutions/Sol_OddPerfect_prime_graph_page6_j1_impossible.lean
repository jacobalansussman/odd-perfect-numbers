import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

private lemma geom_sum_mul_sub_one {R : Type*} [CommRing R] (z : R) (v : ℕ) :
    (z - 1) * ∑ i ∈ Finset.range v, z ^ i = z ^ v - 1 := by
  induction v with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma geom_sum_gt_mul (v z : ℕ) (hv : 5 ≤ v) (hz : 3 ≤ z) :
    v * z < ∑ i ∈ Finset.range v, z ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 5 := ⟨v - 5, by omega⟩
  have hpow : (k + 5) * z < z ^ (k + 4) := by
    induction k with
    | zero =>
      have hz2 : 9 ≤ z * z := Nat.mul_le_mul hz hz
      have hz3 : 27 ≤ z * (z * z) := Nat.mul_le_mul hz hz2
      have hz4 : 27 * z ≤ z * (z * z) * z := Nat.mul_le_mul_right z hz3
      have hring : z ^ (0 + 4) = z * (z * z) * z := by ring
      change 5 * z < z ^ (0 + 4)
      omega
    | succ k ih =>
      have hle : z ≤ (k + 5) * z := Nat.le_mul_of_pos_left z (by omega)
      have hadd : (k + 1 + 5) * z = (k + 5) * z + z := by ring
      have h2 : 3 * z ^ (k + 4) ≤ z * z ^ (k + 4) := Nat.mul_le_mul_right _ hz
      have h3 : z ^ (k + 1 + 4) = z * z ^ (k + 4) := by ring
      omega
  rw [Finset.sum_range_succ]
  omega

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

theorem solution {v z t b n_b r : ℕ}
    (hv : 5 ≤ v) (hz : 3 ≤ z) (htP : Nat.Prime t)
    (hGv : ∑ i ∈ Finset.range v, z ^ i = v * t)
    (hSt : (t ^ 2 : ℤ) ∣ (z : ℤ) * (b : ℤ) ^ r - (1 + (t : ℤ)))
    (hvb : v ∣ n_b)
    (hb : (t ^ 2 : ℤ) ∣ (b : ℤ) ^ n_b - 1)
    (hndvd : ¬ t ∣ n_b) : False := by
  have hzt : z < t := Nat.lt_of_mul_lt_mul_left (hGv ▸ geom_sum_gt_mul v z hv hz)
  obtain ⟨m, rfl⟩ := hvb
  have hGvZ : ∑ i ∈ Finset.range v, (z : ℤ) ^ i = (v : ℤ) * (t : ℤ) := by
    have hsum : ∀ n : ℕ, ((∑ i ∈ Finset.range n, z ^ i : ℕ) : ℤ) = ∑ i ∈ Finset.range n, (z : ℤ) ^ i := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => simp [Finset.sum_range_succ, ih]
    rw [← hsum v, hGv]; push_cast; rfl
  have hzv : (z : ℤ) ^ v = 1 + ((v : ℤ) * ((z : ℤ) - 1)) * (t : ℤ) := by
    have hg := geom_sum_mul_sub_one (z : ℤ) v; rw [hGvZ] at hg; linear_combination -hg
  have hzm : (t ^ 2 : ℤ) ∣ ((z : ℤ) ^ v) ^ m - (1 + (m : ℤ) * ((v : ℤ) * ((z : ℤ) - 1)) * (t : ℤ)) := by
    rw [hzv]; exact one_add_mul_pow_sub_dvd_sq _ _ m
  have hbr : (t ^ 2 : ℤ) ∣ ((b : ℤ) ^ (v * m)) ^ r - 1 := dvd_pow_sub_one hb r
  have hSt_pow : (t ^ 2 : ℤ) ∣ ((z : ℤ) * (b : ℤ) ^ r) ^ (v * m) - (1 + (t : ℤ)) ^ (v * m) :=
    dvd_pow_sub_pow hSt (v * m)
  have h1t_pow : (t ^ 2 : ℤ) ∣ (1 + (t : ℤ)) ^ (v * m) - (1 + ((v * m : ℕ) : ℤ) * (t : ℤ)) := by
    simpa [one_mul] using one_add_mul_pow_sub_dvd_sq 1 (t : ℤ) (v * m)
  obtain ⟨q1, hq1⟩ := hzm; obtain ⟨q2, hq2⟩ := hbr
  obtain ⟨q3, hq3⟩ := hSt_pow; obtain ⟨q4, hq4⟩ := h1t_pow
  rw [← pow_mul] at hq1
  have hpow_eq : ((z : ℤ) * (b : ℤ) ^ r) ^ (v * m) = (z : ℤ) ^ (v * m) * ((b : ℤ) ^ (v * m)) ^ r := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r (v * m)]
  rw [hpow_eq] at hq3
  have hfinal : (t ^ 2 : ℤ) ∣ ((v * m : ℕ) : ℤ) * ((z : ℤ) - 2) * (t : ℤ) := by
    refine ⟨q3 + q4 - q1 - (z : ℤ) ^ (v * m) * q2, ?_⟩
    push_cast at hq4 ⊢; linear_combination hq3 + hq4 - hq1 - (z : ℤ) ^ (v * m) * hq2
  obtain ⟨k, hk⟩ := hfinal
  have ht_dvdZ : (t : ℤ) ∣ ((v * m * (z - 2) : ℕ) : ℤ) := by
    refine ⟨k, ?_⟩
    have hsub : ((z - 2 : ℕ) : ℤ) = (z : ℤ) - 2 := Nat.cast_sub (by omega)
    have hmul : ((v * m * (z - 2) : ℕ) : ℤ) * (t : ℤ) = ((t : ℤ) * k) * (t : ℤ) := by
      push_cast at hk ⊢; rw [hsub]; linear_combination hk
    exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr htP.ne_zero) hmul
  have ht_dvd : t ∣ (v * m) * (z - 2) := Int.natCast_dvd_natCast.mp ht_dvdZ
  rcases htP.dvd_mul.mp ht_dvd with hvm | hz2
  · exact hndvd hvm
  · have hle := Nat.le_of_dvd (by omega) hz2; omega
