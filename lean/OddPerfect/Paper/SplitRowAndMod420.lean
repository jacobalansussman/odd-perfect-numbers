import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OddPerfect.Paper.SplitRow

open scoped BigOperators

/-! ## Section 1: `R11-1` Mod-420 `{2, 4, 6}` Euler-Prime Classification -/

/-- The `48` candidate Euler prime residues modulo `420`: coprime to `420` and `≡ 1 (mod 4)`. -/
def eulerMod420 : Finset ℕ :=
  (Finset.range 420).filter (fun q => Nat.Coprime q 420 ∧ q % 4 = 1)

theorem eulerMod420_card : eulerMod420.card = 48 := by
  decide

/-- Exactly `15` of the `48` Euler residues mod `420` admit no prime `p` with
`q ∣ Φ_3(p)`, `q ∣ Φ_5(p)`, or `q ∣ Φ_7(p)` (failing `q ≡ 1` mod `3, 5, 7`). -/
theorem mod420_impossible_count_eq_15 :
    (eulerMod420.filter (fun q => q % 3 ≠ 1 ∧ q % 5 ≠ 1 ∧ q % 7 ≠ 1)).card = 15 := by
  decide

/-- The complementary `33` Euler residues mod `420` satisfy at least one of
`q ≡ 1 (mod 3)`, `q ≡ 1 (mod 5)`, or `q ≡ 1 (mod 7)`. -/
theorem mod420_live_count_eq_33 :
    (eulerMod420.filter (fun q => q % 3 = 1 ∨ q % 5 = 1 ∨ q % 7 = 1)).card = 33 := by
  decide

/-! ## Section 2: `R11-1` Exact Large-`Q` Lock Sum Identity -/

private lemma icc_one_succ (M : ℕ) :
    Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma succ_not_mem_icc_one (M : ℕ) : M + 1 ∉ Finset.Icc 1 M := by
  simp only [Finset.mem_Icc]
  omega

/-- Exact closed form for the `R11-1` Large-`Q` exponent lock across `M` even classes:
`3 * ∑_{m=1}^M (2*m*C)*(2*m) = 2 * M * (M + 1) * (2 * M + 1) * C`. -/
theorem large_Q_sum_formula (M C : ℕ) :
    3 * ∑ m ∈ Finset.Icc 1 M, (2 * m * C) * (2 * m) =
      2 * M * (M + 1) * (2 * M + 1) * C := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [icc_one_succ, Finset.sum_insert (succ_not_mem_icc_one M)]
    have hmul :
        3 * ((2 * (M + 1) * C) * (2 * (M + 1)) + ∑ m ∈ Finset.Icc 1 M, (2 * m * C) * (2 * m)) =
          3 * ((2 * (M + 1) * C) * (2 * (M + 1))) +
            3 * ∑ m ∈ Finset.Icc 1 M, (2 * m * C) * (2 * m) := by
      ring
    rw [hmul, ih]
    ring

/-! ## Section 3: Pure-Chain Algebraic Identities & Nonsquare Sandwiches -/

def G3 (x : ℤ) : ℤ := x ^ 2 + x + 1
def G5 (x : ℤ) : ℤ := x ^ 4 + x ^ 3 + x ^ 2 + x + 1
def G7 (x : ℤ) : ℤ := x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1

def G3Nat (x : ℕ) : ℕ := x ^ 2 + x + 1
def G5Nat (x : ℕ) : ℕ := x ^ 4 + x ^ 3 + x ^ 2 + x + 1
def G7Nat (x : ℕ) : ℕ := x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1

/-- Exact Fletcher–Nielsen–Ochem identity forbidding any pure `5 → 3` step. -/
theorem G3_G5_factorization (x : ℤ) :
    G3 (G5 x) =
      (x ^ 2 - x + 1) * (x ^ 6 + 3 * x ^ 5 + 5 * x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 + 6 * x + 3) := by
  unfold G3 G5
  ring

private lemma not_prime_of_mul_ge_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ Nat.Prime (a * b) := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd a ⟨b, rfl⟩ with h1 | h2
  · omega
  · have hlt : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

/-- For every integer `x ≥ 2`, `G3Nat (G5Nat x)` is strictly composite. -/
theorem G3Nat_G5Nat_not_prime (x : ℕ) (hx : 2 ≤ x) : ¬ Nat.Prime (G3Nat (G5Nat x)) := by
  cases x with
  | zero => omega
  | succ y =>
    have hy : 1 ≤ y := by omega
    have hfac :
        G3Nat (G5Nat (y + 1)) =
          (y ^ 2 + y + 1) *
            ((y + 1) ^ 6 + 3 * (y + 1) ^ 5 + 5 * (y + 1) ^ 4 + 6 * (y + 1) ^ 3 +
              7 * (y + 1) ^ 2 + 6 * (y + 1) + 3) := by
      unfold G3Nat G5Nat
      ring
    rw [hfac]
    apply not_prime_of_mul_ge_two
    · have hsq : 1 ≤ y ^ 2 := by nlinarith
      omega
    · omega

private lemma not_sq_between_consecutive (a n : ℤ) (ha : 0 ≤ a)
    (hlo : a ^ 2 < n) (hhi : n < (a + 1) ^ 2) : ¬ ∃ k : ℤ, n = k ^ 2 := by
  rintro ⟨k, rfl⟩
  rcases le_total 0 k with hk | hk
  · have h1 : a < k := by nlinarith
    have h2 : k < a + 1 := by nlinarith
    omega
  · have h1 : a < -k := by nlinarith
    have h2 : -k < a + 1 := by nlinarith
    omega

/-- `4 * G5 x - 3` is never a square for `x ≥ 5` (via the `8 * U5` consecutive-integer sandwich). -/
theorem four_G5_sub_three_not_sq_of_ge_five (x : ℤ) (hx : 5 ≤ x) :
    ¬ ∃ k : ℤ, 4 * G5 x - 3 = k ^ 2 := by
  intro ⟨k, hk⟩
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have ha : 0 ≤ 16 * x ^ 2 + 8 * x + 6 := by linarith only [hx, hx2]
  have hlo : (16 * x ^ 2 + 8 * x + 6) ^ 2 < 64 * (4 * G5 x - 3) := by
    have hid : 64 * (4 * G5 x - 3) - (16 * x ^ 2 + 8 * x + 6) ^ 2 = 160 * x + 28 := by
      unfold G5; ring
    linarith only [hid, hx]
  have hhi : 64 * (4 * G5 x - 3) < (16 * x ^ 2 + 8 * x + 6 + 1) ^ 2 := by
    have hid :
        (16 * x ^ 2 + 8 * x + 6 + 1) ^ 2 - 64 * (4 * G5 x - 3) =
          32 * (x - 5) ^ 2 + 176 * (x - 5) + 65 := by
      unfold G5; ring
    have hsq : 0 ≤ (x - 5) ^ 2 := sq_nonneg (x - 5)
    linarith only [hid, hsq, hx]
  exact not_sq_between_consecutive (16 * x ^ 2 + 8 * x + 6) (64 * (4 * G5 x - 3)) ha hlo hhi
    ⟨8 * k, by rw [hk]; ring⟩

/-- Small case `x = 3`: `4 * G5 3 - 3 = 481` lies strictly between `21^2` and `22^2`. -/
theorem four_G5_three_not_sq : ¬ ∃ k : ℤ, 4 * G5 3 - 3 = k ^ 2 :=
  not_sq_between_consecutive 21 (4 * G5 3 - 3) (by norm_num)
    (by unfold G5; norm_num) (by unfold G5; norm_num)

/-- `4 * G7 x - 3` is never a square for `x ≥ 7` (via the `8 * U7` consecutive-integer sandwich). -/
theorem four_G7_sub_three_not_sq_of_ge_seven (x : ℤ) (hx : 7 ≤ x) :
    ¬ ∃ k : ℤ, 4 * G7 x - 3 = k ^ 2 := by
  intro ⟨k, hk⟩
  have h7 : 0 ≤ x - 7 := by omega
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg (by omega) 3
  have ha : 0 ≤ 16 * x ^ 3 + 8 * x ^ 2 + 6 * x + 5 := by linarith only [hx, hx2, hx3]
  have hlo : (16 * x ^ 3 + 8 * x ^ 2 + 6 * x + 5) ^ 2 < 64 * (4 * G7 x - 3) := by
    have hid :
        64 * (4 * G7 x - 3) - (16 * x ^ 3 + 8 * x ^ 2 + 6 * x + 5) ^ 2 =
          140 * x ^ 2 + 196 * x + 39 := by
      unfold G7; ring
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    linarith only [hid, hsq, hx]
  have hhi : 64 * (4 * G7 x - 3) < (16 * x ^ 3 + 8 * x ^ 2 + 6 * x + 5 + 1) ^ 2 := by
    have hid :
        (16 * x ^ 3 + 8 * x ^ 2 + 6 * x + 5 + 1) ^ 2 - 64 * (4 * G7 x - 3) =
          32 * (x - 7) ^ 3 + 548 * (x - 7) ^ 2 + 2784 * (x - 7) + 3584 := by
      unfold G7; ring
    have hsq : 0 ≤ (x - 7) ^ 2 := sq_nonneg (x - 7)
    have hcube : 0 ≤ (x - 7) ^ 3 := pow_nonneg h7 3
    linarith only [hid, hsq, hcube, h7]
  exact not_sq_between_consecutive (16 * x ^ 3 + 8 * x ^ 2 + 6 * x + 5)
    (64 * (4 * G7 x - 3)) ha hlo hhi ⟨8 * k, by rw [hk]; ring⟩

/-- Small cases `x = 3` (`4369`) and `x = 5` (`78121`) for `4 * G7 x - 3`. -/
theorem four_G7_three_five_not_sq :
    (¬ ∃ k : ℤ, 4 * G7 3 - 3 = k ^ 2) ∧ (¬ ∃ k : ℤ, 4 * G7 5 - 3 = k ^ 2) := by
  constructor
  · exact not_sq_between_consecutive 66 (4 * G7 3 - 3) (by norm_num)
      (by unfold G7; norm_num) (by unfold G7; norm_num)
  · exact not_sq_between_consecutive 279 (4 * G7 5 - 3) (by norm_num)
      (by unfold G7; norm_num) (by unfold G7; norm_num)

/-! ## Section 4: Exact Mod-41 (`Branching.md` §1) & Mod-73 (`B-MOD73-Q109`) Chain Kills -/

def step41 (j t : ℕ) : Option ℕ :=
  let v := (if j = 3 then G3Nat t else if j = 5 then G5Nat t else G7Nat t) % 41
  if v = 0 then none else some v

def runAlt41 : Bool → ℕ → ℕ → Option ℕ
  | _, 0, t => some t
  | isFive, n + 1, t =>
    match step41 (if isFive then 5 else 7) t with
    | none => none
    | some t' => runAlt41 (!isFive) n t'

def runInit3ThenAlt41 (startFive : Bool) (n t : ℕ) : Option ℕ :=
  match step41 3 t with
  | none => none
  | some t' => runAlt41 startFive n t'

/-- Exact mod-41 emptiness of all four `{3, 5, 7}` pure-chain words (`Branching.md` §1):
`5757...` at step `27`, `7575...` at step `26`, `3575...` at step `24`, `3757...` at step `25`. -/
theorem mod41_pure_chains_empty :
    (∀ t : Fin 41, runAlt41 true 27 t.val = none) ∧
    (∀ t : Fin 41, runAlt41 false 26 t.val = none) ∧
    (∀ t : Fin 41, runInit3ThenAlt41 true 23 t.val = none) ∧
    (∀ t : Fin 41, runInit3ThenAlt41 false 24 t.val = none) := by
  decide

/-- Single pair-step of `S1-THM2-Q109` modulo `73` (`109⁻¹ ≡ 71 mod 73`):
`p ↦ q := Φ_3(p) * 71 mod 73 ↦ p' := Φ_5(q) mod 73`, returning `none` upon hitting `0 mod 73`. -/
def stepQ109Mod73 (p : ℕ) : Option ℕ :=
  let q := (G3Nat p * 71) % 73
  if q = 0 then none
  else
    let p' := G5Nat q % 73
    if p' = 0 then none else some p'

def iterQ109Mod73 : ℕ → ℕ → Option ℕ
  | 0, p => some p
  | n + 1, p =>
    match stepQ109Mod73 p with
    | none => none
    | some p' => iterQ109Mod73 n p'

theorem inv_109_mod_73 : (109 * 71) % 73 = 1 := by decide

/-- **Theorem `B-MOD73-Q109`**: Every `S1-THM2-Q109` chain hits `0 (mod 73)` in `≤ 11` pair-steps
(with exact `10`-step witness `20 → … → 8` terminating at `Φ_3(8) = 73`). -/
theorem mod73_Q109_all_chains_terminate :
    (∀ p : Fin 73, p.val ≠ 0 → iterQ109Mod73 11 p.val = none) ∧
    iterQ109Mod73 10 20 = some 8 ∧
    G3Nat 8 = 73 := by
  decide

/-! ## Section 5: `Branching.md` §5 Exact `b ≤ 1` Abundancy Contradiction -/

/-- Exact rational inequalities closing `Branching.md` §5 (`b ≥ 2` split ordinary rows
for every `{2, 4, 6}`-OPN, independent of least prime, Euler prime, and Euler exponent). -/
theorem branching_b_le_1_abundancy_contradiction :
    ((19 : ℚ) / 18) * (13 / 12) ^ 2 < 124 / 100 ∧
    ((7 : ℚ) / 6) * (48 / 47) < 120 / 100 ∧
    ((13 : ℚ) / 9) * (12 / 11) < 158 / 100 ∧
    ((31 : ℚ) / 25) * (30 / 29) < 129 / 100 ∧
    ((152 : ℚ) / 100) * (129 / 100) < 2 ∧
    ((158 : ℚ) / 100) * (126 / 100) < 2 ∧
    ((158 : ℚ) / 100) * (124 / 100) < 2 ∧
    ((13 : ℚ) / 9) * (31 / 25) * (183 / 169) * (993 / 961) > 2 := by
  norm_num

end OddPerfect.Paper.SplitRow
