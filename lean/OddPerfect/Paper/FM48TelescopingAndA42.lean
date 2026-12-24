import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace OddPerfect.Paper.FM48AndA42

/-! ## Section 1: Universal Crossing-Heavy-Edge Kill (ALL Even `4 ≤ B < A`) -/

private lemma cross_heavy_term1_B4_ge8 {A x : ℕ} (hA : 8 ≤ A) (hx : 7 ≤ x) :
    15 ^ A < 8 ^ A * x ^ (A - 3) := by
  have h7 : 15 ^ A < 8 ^ A * 7 ^ (A - 3) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hA
    clear hA
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk : 8 + (k + 1) - 3 = (8 + k - 3) + 1 := by omega
      rw [hk, ← Nat.add_assoc, pow_succ, pow_succ, pow_succ]
      have h1 : 8 ^ (8 + k) * 8 * (7 ^ (8 + k - 3) * 7) =
          (8 ^ (8 + k) * 7 ^ (8 + k - 3)) * 56 := by ring
      rw [h1]
      have h2 := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 15)
      have h3 := Nat.mul_le_mul_left (8 ^ (8 + k) * 7 ^ (8 + k - 3)) (by decide : 15 ≤ 56)
      exact lt_of_lt_of_le h2 h3
  exact lt_of_lt_of_le h7 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))

private lemma cross_heavy_term2_B4_ge8 {A x : ℕ} (hA : 8 ≤ A) (hx : 7 ≤ x) :
    10 ^ (A - 1) < x ^ (3 * (A - 1) - 8) := by
  have h7 : 10 ^ (A - 1) < 7 ^ (3 * (A - 1) - 8) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hA
    clear hA
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : 8 + (k + 1) - 1 = (8 + k - 1) + 1 := by omega
      have h2 : 3 * ((8 + k - 1) + 1) - 8 = (3 * (8 + k - 1) - 8) + 3 := by omega
      rw [h1, h2, pow_succ, pow_add]
      have h3 := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 10)
      have h4 := Nat.mul_le_mul_left (7 ^ (3 * (8 + k - 1) - 8)) (by decide : 10 ≤ 7 ^ 3)
      exact lt_of_lt_of_le h3 h4
  exact lt_of_lt_of_le h7 (Nat.pow_le_pow_left hx _)

private lemma cross_heavy_term1_Bge6 {A B x : ℕ} (hB : 6 ≤ B) (hBA : B + 2 ≤ A) (hx : 5 ≤ x) :
    15 ^ A < 8 ^ A * x ^ (A * (B - 3) - (B - 1)) := by
  have hexp : 2 * A ≤ A * (B - 3) - (B - 1) := by
    have hmul : A * 3 ≤ A * (B - 3) := Nat.mul_le_mul_left A (by omega)
    omega
  have h5 : 15 ^ A < 8 ^ A * 5 ^ (2 * A) := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_lt_pow_left (by norm_num : 15 < 8 * 5 ^ 2) (by omega)
  have hpow : 5 ^ (2 * A) ≤ x ^ (A * (B - 3) - (B - 1)) :=
    le_trans (Nat.pow_le_pow_right (by omega) hexp) (Nat.pow_le_pow_left hx _)
  exact lt_of_lt_of_le h5 (Nat.mul_le_mul_left _ hpow)

private lemma cross_heavy_term2_Bge6 {A B x : ℕ} (hB : 6 ≤ B) (hBA : B + 2 ≤ A) (hx : 5 ≤ x) :
    10 ^ (A - 1) < x ^ ((A - 1) * (B - 1) - 2 * B) := by
  have hexp : 2 * (A - 1) ≤ (A - 1) * (B - 1) - 2 * B := by
    have h1 : (A - 1) * 5 ≤ (A - 1) * (B - 1) := Nat.mul_le_mul_left (A - 1) (by omega)
    omega
  have h5 : 10 ^ (A - 1) < 5 ^ (2 * (A - 1)) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num : 10 < 5 ^ 2) (by omega)
  exact lt_of_lt_of_le h5
    (le_trans (Nat.pow_le_pow_right (by omega) hexp) (Nat.pow_le_pow_left hx _))

theorem universal_crossing_heavy_kill {A B x : ℕ}
    (hB : 4 ≤ B) (hBA : B + 2 ≤ A)
    (hx : (B = 4 ∧ A = 6 → 11 ≤ x) ∧ (B = 4 ∧ 8 ≤ A → 7 ≤ x) ∧ (6 ≤ B → 5 ≤ x))
    (hBeven : Even B) (hAeven : Even A) :
    15 ^ A < 8 ^ A * x ^ (A * (B - 3) - (B - 1)) ∧
    10 ^ (A - 1) < x ^ ((A - 1) * (B - 1) - 2 * B) := by
  rcases hBeven with ⟨b, rfl⟩; rcases hAeven with ⟨a, rfl⟩
  by_cases hb2 : b = 2
  · subst hb2
    by_cases ha3 : a = 3
    · subst ha3
      have hx11 : 11 ≤ x := hx.1 ⟨rfl, rfl⟩
      constructor
      · exact lt_of_lt_of_le (by norm_num : 15 ^ 6 < 8 ^ 6 * 11 ^ 3)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx11 3))
      · exact lt_of_lt_of_le (by norm_num : 10 ^ 5 < 11 ^ 7)
          (Nat.pow_le_pow_left hx11 7)
    · have ha4 : 8 ≤ a + a := by omega
      have hx7 : 7 ≤ x := hx.2.1 ⟨rfl, ha4⟩
      have he1 : (a + a) * (2 + 2 - 3) - (2 + 2 - 1) = (a + a) - 3 := by omega
      have he2 : (a + a - 1) * (2 + 2 - 1) - 2 * (2 + 2) = 3 * (a + a - 1) - 8 := by omega
      rw [he1, he2]
      exact ⟨cross_heavy_term1_B4_ge8 ha4 hx7, cross_heavy_term2_B4_ge8 ha4 hx7⟩
  · have hB6 : 6 ≤ b + b := by omega
    exact ⟨cross_heavy_term1_Bge6 hB6 hBA (hx.2.2 hB6),
      cross_heavy_term2_Bge6 hB6 hBA (hx.2.2 hB6)⟩

/-! ## Section 2: Exact 5-Line FM48 Telescoping Recurrence Lemma (`Handoff #76` Thm U1-2) -/

/-- Exact closed form of the weighted dyadic tail `∑_{k < n} k / 2^k` over `ℚ`. -/
theorem dyadic_linear_sum_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) / (2 : ℚ) ^ k ≤ 2 := by
  suffices h : ∀ m, ∑ k ∈ Finset.range (m + 1), (k : ℚ) / (2 : ℚ) ^ k =
      2 - ((m : ℚ) + 2) / (2 : ℚ) ^ m by
    cases n with
    | zero => simp
    | succ m =>
      rw [h m]
      have hpos : (0 : ℚ) ≤ ((m : ℚ) + 2) / (2 : ℚ) ^ m := by positivity
      linarith only [hpos]
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℚ) ^ (m + 1) = 2 * (2 : ℚ) ^ m := by ring
    have hp : (2 : ℚ) ^ m ≠ 0 := by positivity
    field_simp [hpow, hp]
    push_cast
    ring

/-- Exact universal base inequality `(2 * Y₀ + 16)^2 ≤ 2^(Y₀ + 9)` for ALL `Y₀ ≥ 12`. -/
theorem fm48_telescoping_base_ineq {Y₀ : ℕ} (hY : 12 ≤ Y₀) :
    (2 * Y₀ + 16) ^ 2 ≤ 2 ^ (Y₀ + 9) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hY
  clear hY
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : (2 * (12 + (k + 1)) + 16) ^ 2 ≤ 2 * (2 * (12 + k) + 16) ^ 2 := by
      have hid : (2 * (12 + (k + 1)) + 16) ^ 2 + (4 * k ^ 2 + 152 * k + 1436) =
          2 * (2 * (12 + k) + 16) ^ 2 := by ring
      omega
    have hpow : 2 ^ (12 + (k + 1) + 9) = 2 * 2 ^ (12 + k + 9) := by
      rw [show 12 + (k + 1) + 9 = (12 + k + 9) + 1 by omega, pow_succ']
    rw [hpow]
    exact le_trans hstep (Nat.mul_le_mul_left 2 ih)

theorem exact_telescoping_recurrence {n : ℕ} (Y M : ℕ → ℚ) (c : ℕ → ℚ) (B : ℚ)
    (hM0 : M 0 = 1) (hMpos : ∀ j ≤ n, 0 < M j)
    (hstep : ∀ j < n, Y (j + 1) / M (j + 1) ≤ Y j / M j + c j)
    (hsum : ∑ j ∈ Finset.range n, c j ≤ B) :
    Y n ≤ (Y 0 + B) * M n := by
  have htele : ∀ k ≤ n, Y k / M k ≤ Y 0 + ∑ j ∈ Finset.range k, c j := by
    intro k hk
    induction k with
    | zero => simp [hM0]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 := hstep k (by omega)
      have h2 := ih (by omega)
      linarith only [h1, h2]
  have hfin := htele n le_rfl
  have hdiv : Y n / M n ≤ Y 0 + B := by linarith only [hfin, hsum]
  exact (div_le_iff₀ (hMpos n le_rfl)).mp hdiv

/-! ## Section 3: Theorem A42 Algebraic Core (`(3, 5; 7)` Balanced Curve Kill) -/

/-- Geometric cyclotomic polynomial `Φ_m(X) = ∑_{i < m} X^i` over `Polynomial (ZMod 2)`. -/
noncomputable def phi2 (m : ℕ) (P : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range m, P ^ i

/-- In `Polynomial (ZMod 2)`, `Φ_m(1) = 1` for every odd `m = 2*k + 1`. -/
theorem phi2_odd_at_one (k : ℕ) : phi2 (2 * k + 1) (1 : Polynomial (ZMod 2)) = 1 := by
  unfold phi2
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h2 : ((2 : ℕ) : Polynomial (ZMod 2)) = 0 := by
    rw [← Polynomial.C_eq_natCast]
    exact (congrArg Polynomial.C (by decide : ((2 : ℕ) : ZMod 2) = 0)).trans (map_zero _)
  rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]

/-- **Theorem A42 (Simultaneous Non-Constancy Core)**: If `W₁, Q, W₂ ∈ 𝔽₂[u]` satisfy
`Q ∣ Φ₃(W₁)`, `Q ∣ Φ₅(W₂)`, `W₁ * W₂ ∣ Φ₇(Q)`, each evaluates to `1` at `u = 0` (forcing any
constant polynomial among them to equal `1`), and at least one is non-constant (`natDegree ≥ 1`),
then ALL THREE are simultaneously non-constant! -/
theorem a42_simultaneous_nonconst {W₁ Q W₂ : Polynomial (ZMod 2)}
    (hW10 : W₁.eval 0 = 1) (hQ0 : Q.eval 0 = 1) (hW20 : W₂.eval 0 = 1)
    (hQ1 : Q ∣ phi2 3 W₁) (hQ2 : Q ∣ phi2 5 W₂) (hW12 : W₁ * W₂ ∣ phi2 7 Q)
    (hnonconst : 1 ≤ W₁.natDegree ∨ 1 ≤ Q.natDegree ∨ 1 ≤ W₂.natDegree) :
    1 ≤ W₁.natDegree ∧ 1 ≤ Q.natDegree ∧ 1 ≤ W₂.natDegree := by
  have const_eq_one : ∀ P : Polynomial (ZMod 2), P.natDegree = 0 → P.eval 0 = 1 → P = 1 := by
    intro P hdeg hev
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hev ⊢
    rw [Polynomial.eval_C] at hev
    rw [hev, map_one]
  have dvd_one_deg : ∀ P : Polynomial (ZMod 2), P ∣ 1 → P.natDegree = 0 := fun P h =>
    Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h)
  have hQ_zero_imp : Q.natDegree = 0 → W₁.natDegree = 0 ∧ W₂.natDegree = 0 := by
    intro hQd
    have hQ1' := const_eq_one Q hQd hQ0
    rw [hQ1', phi2_odd_at_one 3] at hW12
    exact ⟨dvd_one_deg W₁ (dvd_trans (dvd_mul_right W₁ W₂) hW12),
      dvd_one_deg W₂ (dvd_trans (dvd_mul_left W₂ W₁) hW12)⟩
  have hW1_zero_imp : W₁.natDegree = 0 → Q.natDegree = 0 := by
    intro hW1d
    rw [const_eq_one W₁ hW1d hW10, phi2_odd_at_one 1] at hQ1
    exact dvd_one_deg Q hQ1
  have hW2_zero_imp : W₂.natDegree = 0 → Q.natDegree = 0 := by
    intro hW2d
    rw [const_eq_one W₂ hW2d hW20, phi2_odd_at_one 2] at hQ2
    exact dvd_one_deg Q hQ2
  refine ⟨?_, ?_, ?_⟩ <;> by_contra h <;> push Not at h
  · have h0 : W₁.natDegree = 0 := by omega
    have hQ0' := hW1_zero_imp h0; have ⟨_, hW20'⟩ := hQ_zero_imp hQ0'; omega
  · have h0 : Q.natDegree = 0 := by omega
    have ⟨hW10', hW20'⟩ := hQ_zero_imp h0; omega
  · have h0 : W₂.natDegree = 0 := by omega
    have hQ0' := hW2_zero_imp h0; have ⟨hW10', _⟩ := hQ_zero_imp hQ0'; omega

/-- **Theorem A42 (Unique `d₁ ≤ 11` Survivor Elimination)**: Under `Loci.md` Cor 2
(`6 ∣ d₁`, `6 ∣ d₂`, `8 ∣ d_q`), balance (`d₁ + d₂ ≤ 2 * d_q`), and `A37` strict cofactor cones,
`(d₁, d_q, d₂) = (6, 8, 6)` is the UNIQUE positive balanced `(3, 5; 7)` degree triple with
`d₁ ≤ 11`. -/
theorem a42_unique_357_triple_le_11 {d₁ dq d₂ : ℕ}
    (hd1_pos : 1 ≤ d₁) (hdq_pos : 1 ≤ dq) (hd2_pos : 1 ≤ d₂)
    (hd1_le : d₁ ≤ 11) (h6_1 : 6 ∣ d₁) (h6_2 : 6 ∣ d₂) (h8_q : 8 ∣ dq)
    (hbal : d₁ + d₂ ≤ 2 * dq)
    (hcone1 : d₁ + 2 ≤ 6 * (2 * d₁ - dq)) (hcone1_ok : dq ≤ 2 * d₁) :
    d₁ = 6 ∧ dq = 8 ∧ d₂ = 6 := by
  rcases h6_1 with ⟨a, rfl⟩; rcases h6_2 with ⟨b, rfl⟩; rcases h8_q with ⟨c, rfl⟩
  omega

end OddPerfect.Paper.FM48AndA42
