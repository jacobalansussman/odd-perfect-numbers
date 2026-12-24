import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Cyclotomic 3D Star Bounds, Palindromic Cofactor Duality, and Low-Degree Curve Obstructions
Unconditional algebraic kernel for the flagship Odd Perfect Number paper (`OddPerfect.Paper.Cyclotomic3D`):
- `phi5_2star_lt_3xy` (`Trees.md` Prop 1) & `phi7_2star_lt_3xy2` (Prop A33).
- `palindromic_cofactor_duality` & `cofactor_congruence_k_sub_one` (Theorem A37).
- `res_468_pos_mod2_kill`, `res_468_neg_mod2_kill`, `phi7_factor_mod11`, `a38_610_no_sol_mod11` (Theorems A38.1–A38.2).
- `phiGeom_deriv_at_one_val` & `M5_no_root_mod3` (Theorem A34(1) Core).
-/

open scoped BigOperators
namespace OddPerfect.Paper.Cyclotomic3D

/-! ### Section 1: Exact Cyclotomic 2-Star Bounds (`Φ_5` and `Φ_7`) -/

lemma lt_of_zmod_eq_ne {q a b B : ℕ} (h : (a : ZMod q) = (b : ZMod q))
    (hne : a ≠ b) (ha : a < B) (hb : b < B) : q < B := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (b - a) q).mp (by rw [Nat.cast_sub hab.le, h, sub_self]))
    omega
  · have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (a - b) q).mp (by rw [Nat.cast_sub hba.le, h, sub_self]))
    omega

lemma phi5_factor_mod {R : Type*} [CommRing R] (x y : R)
    (hx : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = 0) :
    (y - x) * (y - x ^ 2) * (y - x ^ 3) * (y - x ^ 4) = y ^ 4 + y ^ 3 + y ^ 2 + y + 1 := by
  linear_combination
    (x ^ 6 - x ^ 5 + x - 1 + y * (-x ^ 5 + x - 1) + y ^ 2 * (x ^ 3 + x - 1) - y ^ 3) * hx

lemma phi7_factor_mod {R : Type*} [CommRing R] (x y : R)
    (hx : x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = 0) :
    (y - x) * (y - x ^ 2) * (y - x ^ 3) * (y - x ^ 4) * (y - x ^ 5) * (y - x ^ 6) =
      y ^ 6 + y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1 := by
  linear_combination
    ((x ^ 15 - x ^ 14 + x ^ 8 - x ^ 7 + x - 1) + y * (-x ^ 14 + x ^ 8 - x ^ 7 + x - 1)
     + y ^ 2 * (x ^ 12 + x ^ 10 + x ^ 8 - x ^ 7 + x - 1) + y ^ 3 * (-x ^ 9 - x ^ 7 - x ^ 6 + x - 1)
     + y ^ 4 * (x ^ 5 + x ^ 3 + x - 1) - y ^ 5) * hx

lemma phi5_2star_lt_3xy_of_lt {x y q : ℕ} (hx : Nat.Prime x) (hy : Nat.Prime y)
    (hq : Nat.Prime q) (hyx : y < x)
    (hqx : q ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) (hqy : q ∣ y ^ 4 + y ^ 3 + y ^ 2 + y + 1) :
    q < 3 * x * y := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hy2 : 2 ≤ y := hy.two_le
  have hxz : (x : ZMod q) ^ 4 + (x : ZMod q) ^ 3 + (x : ZMod q) ^ 2 + (x : ZMod q) + 1 = 0 := by
    simpa [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) q).mpr hqx
  have hyz : (y : ZMod q) ^ 4 + (y : ZMod q) ^ 3 + (y : ZMod q) ^ 2 + (y : ZMod q) + 1 = 0 := by
    simpa [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (y ^ 4 + y ^ 3 + y ^ 2 + y + 1) q).mpr hqy
  have hx5 : (x : ZMod q) ^ 5 = 1 := by linear_combination ((x : ZMod q) - 1) * hxz
  have hprod : ((y : ZMod q) - x) * ((y : ZMod q) - (x : ZMod q) ^ 2) *
      ((y : ZMod q) - (x : ZMod q) ^ 3) * ((y : ZMod q) - (x : ZMod q) ^ 4) = 0 := by
    rw [phi5_factor_mod (x : ZMod q) (y : ZMod q) hxz, hyz]
  rcases mul_eq_zero.mp hprod with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact lt_of_zmod_eq_ne (sub_eq_zero.mp h1) hyx.ne (by nlinarith) (by nlinarith)
      · have hyx2 : (y : ZMod q) = (x : ZMod q) ^ 2 := sub_eq_zero.mp h2
        have hsum : ((y ^ 2 + x * y + x + y + 1 : ℕ) : ZMod q) = 0 := by
          push_cast; rw [hyx2]; linear_combination hxz
        have hle : q ≤ y ^ 2 + x * y + x + y + 1 :=
          Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ q).mp hsum)
        nlinarith
    · have hyx3 : (y : ZMod q) = (x : ZMod q) ^ 3 := sub_eq_zero.mp h3
      have hy2_x : ((y ^ 2 : ℕ) : ZMod q) = (x : ZMod q) := by
        push_cast; rw [hyx3]; linear_combination (x : ZMod q) * hx5
      have hne : y ^ 2 ≠ x := fun heq => by
        rcases hx.eq_one_or_self_of_dvd y ⟨y, by rw [← heq]; ring⟩ with h | h <;> omega
      exact lt_of_zmod_eq_ne hy2_x hne (by nlinarith) (by nlinarith)
  · have hyx4 : (y : ZMod q) = (x : ZMod q) ^ 4 := sub_eq_zero.mp h4
    have hxy1 : ((x * y : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      push_cast; rw [hyx4]; linear_combination hx5
    exact lt_of_zmod_eq_ne hxy1 (by nlinarith) (by nlinarith) (by nlinarith)

/-- `Trees.md` Proposition 1: for distinct primes `x, y` and prime `q ∣ Φ_5(x), Φ_5(y)`, `q < 3 * x * y`. -/
theorem phi5_2star_lt_3xy {x y q : ℕ} (hx : Nat.Prime x) (hy : Nat.Prime y)
    (hq : Nat.Prime q) (hxy : x ≠ y)
    (hqx : q ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) (hqy : q ∣ y ^ 4 + y ^ 3 + y ^ 2 + y + 1) :
    q < 3 * x * y := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have h := phi5_2star_lt_3xy_of_lt hy hx hq hlt hqy hqx
    rwa [show 3 * y * x = 3 * x * y by ring] at h
  · exact phi5_2star_lt_3xy_of_lt hx hy hq hgt hqx hqy

/-- Proposition A33: for primes `y < x` and prime `q ∣ Φ_7(x), Φ_7(y)`, `q < 3 * x * y^2`. -/
theorem phi7_2star_lt_3xy2 {x y q : ℕ} (hx : Nat.Prime x) (hy : Nat.Prime y)
    (hq : Nat.Prime q) (hyx : y < x)
    (hqx : q ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1)
    (hqy : q ∣ y ^ 6 + y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1) :
    q < 3 * x * y ^ 2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hy2 : 2 ≤ y := hy.two_le
  have hy2_ge : 4 ≤ y ^ 2 := by nlinarith
  have hxy2_eq : x * y ^ 2 = (x * y) * y := by ring
  have hy3_eq : y ^ 3 = y * y ^ 2 := by ring
  have hy3_lt : y ^ 3 < x * y ^ 2 := by nlinarith
  have h3xy2_eq : 3 * x * y ^ 2 = 3 * (x * y ^ 2) := by ring
  have hxz : (x : ZMod q) ^ 6 + (x : ZMod q) ^ 5 + (x : ZMod q) ^ 4 +
      (x : ZMod q) ^ 3 + (x : ZMod q) ^ 2 + (x : ZMod q) + 1 = 0 := by
    simpa [Nat.cast_add, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) q).mpr hqx
  have hyz : (y : ZMod q) ^ 6 + (y : ZMod q) ^ 5 + (y : ZMod q) ^ 4 +
      (y : ZMod q) ^ 3 + (y : ZMod q) ^ 2 + (y : ZMod q) + 1 = 0 := by
    simpa [Nat.cast_add, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff (y ^ 6 + y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1) q).mpr hqy
  have hx7 : (x : ZMod q) ^ 7 = 1 := by linear_combination ((x : ZMod q) - 1) * hxz
  have hprod : ((y : ZMod q) - x) * ((y : ZMod q) - (x : ZMod q) ^ 2) *
      ((y : ZMod q) - (x : ZMod q) ^ 3) * ((y : ZMod q) - (x : ZMod q) ^ 4) *
      ((y : ZMod q) - (x : ZMod q) ^ 5) * ((y : ZMod q) - (x : ZMod q) ^ 6) = 0 := by
    rw [phi7_factor_mod (x : ZMod q) (y : ZMod q) hxz, hyz]
  rcases mul_eq_zero.mp hprod with h15 | h6
  · rcases mul_eq_zero.mp h15 with h14 | h5
    · rcases mul_eq_zero.mp h14 with h13 | h4
      · rcases mul_eq_zero.mp h13 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact lt_of_zmod_eq_ne (sub_eq_zero.mp h1) hyx.ne (by nlinarith) (by nlinarith)
          · have hyx2 : (y : ZMod q) = (x : ZMod q) ^ 2 := sub_eq_zero.mp h2
            have hsum : ((y ^ 3 + x * y ^ 2 + y ^ 2 + x * y + y + x + 1 : ℕ) : ZMod q) = 0 := by
              push_cast; rw [hyx2]; linear_combination hxz
            have hdvd : q ∣ y ^ 3 + x * y ^ 2 + y ^ 2 + x * y + y + x + 1 :=
              (ZMod.natCast_eq_zero_iff _ q).mp hsum
            have hle : q ≤ y ^ 3 + x * y ^ 2 + y ^ 2 + x * y + y + x + 1 :=
              Nat.le_of_dvd (by positivity) hdvd
            by_cases hy3 : 3 ≤ y
            · have h1 : y ^ 2 < x * y := by nlinarith
              have h2 : 3 * (x * y) ≤ x * y ^ 2 := by nlinarith
              have h3 : x + y + 1 < x * y := by nlinarith
              linarith only [hle, hy3_lt, h1, h2, h3]
            · have hy_eq2 : y = 2 := by omega
              subst hy_eq2
              by_cases hx4 : 4 ≤ x
              · nlinarith
              · have hx_eq3 : x = 3 := by omega
                subst hx_eq3
                have hq_le : q ≤ 36 := Nat.le_of_dvd (by decide) (by simpa using hdvd)
                have hne36 : q ≠ 36 := fun h => by subst h; exact absurd hq (by decide)
                omega
        · have hyx3 : (y : ZMod q) = (x : ZMod q) ^ 3 := sub_eq_zero.mp h3
          have hxy2_1 : ((x * y ^ 2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
            push_cast; rw [hyx3]; linear_combination hx7
          exact lt_of_zmod_eq_ne hxy2_1 (by nlinarith) (by nlinarith) (by nlinarith)
      · have hyx4 : (y : ZMod q) = (x : ZMod q) ^ 4 := sub_eq_zero.mp h4
        have hy2_x : ((y ^ 2 : ℕ) : ZMod q) = (x : ZMod q) := by
          push_cast; rw [hyx4]; linear_combination (x : ZMod q) * hx7
        have hne : y ^ 2 ≠ x := fun heq => by
          rcases hx.eq_one_or_self_of_dvd y ⟨y, by rw [← heq]; ring⟩ with h | h <;> omega
        exact lt_of_zmod_eq_ne hy2_x hne (by nlinarith) (by nlinarith)
    · have hyx5 : (y : ZMod q) = (x : ZMod q) ^ 5 := sub_eq_zero.mp h5
      have hy3_x : ((y ^ 3 : ℕ) : ZMod q) = (x : ZMod q) := by
        push_cast; rw [hyx5]; linear_combination ((x : ZMod q) ^ 8 + (x : ZMod q)) * hx7
      have hne : y ^ 3 ≠ x := fun heq => by
        rcases hx.eq_one_or_self_of_dvd y ⟨y ^ 2, by rw [← heq]; ring⟩ with h | h <;> omega
      exact lt_of_zmod_eq_ne hy3_x hne (by omega) (by nlinarith)
  · have hyx6 : (y : ZMod q) = (x : ZMod q) ^ 6 := sub_eq_zero.mp h6
    have hxy1 : ((x * y : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      push_cast; rw [hyx6]; linear_combination hx7
    have hx2 : 2 ≤ x := hx.two_le
    have hxy_lt : x * y < 3 * x * y ^ 2 := by
      have hxy_pos : 0 < x * y := Nat.mul_pos hx.pos hy.pos
      have : 3 * x * y ^ 2 = (3 * y) * (x * y) := by ring
      rw [this]; nlinarith
    exact lt_of_zmod_eq_ne hxy1 (by nlinarith) hxy_lt (by nlinarith)

/-! ### Section 2: Universal Palindromic Cofactor Duality (Theorem A37) -/

def phiGeom {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  ∑ j ∈ Finset.range n, x ^ j

lemma dvd_pow_sub_one_of_dvd_sub {R : Type*} [CommRing R] {W a : R}
    (h : W ∣ a - 1) : ∀ n : ℕ, W ∣ a ^ n - 1
  | 0 => by simp
  | n + 1 => by
      have ih := dvd_pow_sub_one_of_dvd_sub h n
      rw [show a ^ (n + 1) - 1 = a * (a ^ n - 1) + (a - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right ih a) h

lemma phiGeom_sub_one_dvd {R : Type*} [CommRing R] (m : ℕ) (W : R) :
    W ∣ phiGeom (m + 1) W - 1 := by
  unfold phiGeom
  rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
  exact Finset.dvd_sum fun j _ => ⟨W ^ j, by rw [pow_succ']⟩

lemma phiGeom_palindromic_dvd {R : Type*} [CommRing R] (W Q H : R) (hQH : W ∣ Q * H - 1) :
    ∀ n : ℕ, W ∣ H ^ n * phiGeom (n + 1) Q - phiGeom (n + 1) H
  | 0 => by simp [phiGeom]
  | n + 1 => by
      have ih := phiGeom_palindromic_dvd W Q H hQH n
      have hQ : phiGeom (n + 2) Q = phiGeom (n + 1) Q + Q ^ (n + 1) := by
        unfold phiGeom; rw [Finset.sum_range_succ]
      have hH : phiGeom (n + 2) H = H * phiGeom (n + 1) H + 1 := by
        unfold phiGeom; rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      rw [hQ, hH, show H ^ (n + 1) * (phiGeom (n + 1) Q + Q ^ (n + 1)) - (H * phiGeom (n + 1) H + 1) =
          H * (H ^ n * phiGeom (n + 1) Q - phiGeom (n + 1) H) + ((Q * H) ^ (n + 1) - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right ih H) (dvd_pow_sub_one_of_dvd_sub hQH (n + 1))

/-- Theorem A37: In any `CommRing R`, `Φ_{m+1}(W) = Q * H` and `W ∣ Φ_{n+1}(Q)` implies `W ∣ Φ_{n+1}(H)`. -/
theorem palindromic_cofactor_duality {R : Type*} [CommRing R] {m n : ℕ} {W Q H : R}
    (hfac : phiGeom (m + 1) W = Q * H) (hQ : W ∣ phiGeom (n + 1) Q) :
    W ∣ phiGeom (n + 1) H := by
  have hQH : W ∣ Q * H - 1 := by rw [← hfac]; exact phiGeom_sub_one_dvd m W
  simpa using dvd_sub (dvd_mul_of_dvd_right hQ (H ^ n)) (phiGeom_palindromic_dvd W Q H hQH n)

/-- Theorem A37(5): If `Φ_{n+1}(Q) = W_1 * W_2 * K` and `Q ∣ W_1 * W_2 - 1`, then `Q ∣ K - 1`. -/
theorem cofactor_congruence_k_sub_one {R : Type*} [CommRing R] {n : ℕ} {Q W1 W2 K : R}
    (hfac : phiGeom (n + 1) Q = W1 * W2 * K) (hW : Q ∣ W1 * W2 - 1) : Q ∣ K - 1 := by
  have hQ1 : Q ∣ W1 * W2 * K - 1 := by rw [← hfac]; exact phiGeom_sub_one_dvd n Q
  rw [show K - 1 = (W1 * W2 * K - 1) - (W1 * W2 - 1) * K by ring]
  exact dvd_sub hQ1 (dvd_mul_of_dvd_left hW K)

/-! ### Section 3: Mod-2 Resultant Kills (A38.1) & Mod-11 Irreducibility / Exhaustion (A38.2) -/

theorem res_468_pos_mod2_kill (p q : ℤ)
    (h : p ^ 6 + 4 * p ^ 5 * q + 25 * p ^ 4 * q ^ 2 + 50 * p ^ 3 * q ^ 3 +
         55 * p ^ 2 * q ^ 4 + 27 * p * q ^ 5 - 27 * q ^ 6 = 0) : 2 ∣ p ∧ 2 ∣ q := by
  rcases Int.even_or_odd p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases Int.even_or_odd q with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨⟨a, by ring⟩, ⟨b, by ring⟩⟩
  all_goals ring_nf at h; omega

theorem res_468_neg_mod2_kill (p q : ℤ)
    (h : p ^ 6 + 4 * p ^ 5 * q - 17 * p ^ 4 * q ^ 2 - 12 * p ^ 3 * q ^ 3 -
         17 * p ^ 2 * q ^ 4 - 3 * p * q ^ 5 + 9 * q ^ 6 = 0) : 2 ∣ p ∧ 2 ∣ q := by
  rcases Int.even_or_odd p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases Int.even_or_odd q with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨⟨a, by ring⟩, ⟨b, by ring⟩⟩
  all_goals ring_nf at h; omega

theorem neg_three_not_sq_mod11 : ∀ x : ZMod 11, x ^ 2 ≠ (-3 : ZMod 11) := by decide

theorem phi7_factor_mod11 :
    (∀ w : ZMod 11, w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 =
      (w ^ 3 + 5 * w ^ 2 + 4 * w + 10) * (w ^ 3 + 7 * w ^ 2 + 6 * w + 10)) ∧
    (∀ w : ZMod 11, w ^ 3 + 5 * w ^ 2 + 4 * w + 10 ≠ 0) ∧
    (∀ w : ZMod 11, w ^ 3 + 7 * w ^ 2 + 6 * w + 10 ≠ 0) := by
  refine ⟨fun w => ?_, by decide, by decide⟩
  rw [show (w ^ 3 + 5 * w ^ 2 + 4 * w + 10) * (w ^ 3 + 7 * w ^ 2 + 6 * w + 10) =
      w ^ 6 + 12 * w ^ 5 + 45 * w ^ 4 + 78 * w ^ 3 + 144 * w ^ 2 + 100 * w + 100 by ring,
    show (12 : ZMod 11) = 1 by decide, show (45 : ZMod 11) = 1 by decide,
    show (78 : ZMod 11) = 1 by decide, show (144 : ZMod 11) = 1 by decide,
    show (100 : ZMod 11) = 1 by decide]; ring

theorem a38_610_no_sol_mod11 :
    ∀ (b : Bool) (c A1 A2 : ZMod 11), c ≠ 0 →
      let s : ZMod 11 := if b then 1 else 10
      let c2 := c * c; let c3 := c2 * c; let c4 := c2 * c2; let c5 := c4 * c; let c7 := c5 * c2
      let P1 := 6 * (6 * A1 - 4 * c - 1); let P2 := 3 * s * c7 * (4 * c5 + A2 * A2)
      ¬ ((-2 * P2 + P1 * P1 - 2 * A1 + 3 * A1 * A1 + 6 * A2 - 4 * c2 = 0) ∧
         (-4 * s * c3 + 2 * P2 * P1 - A1 * A1 - 2 * A2 + 6 * A2 * A1 - 4 * c3 = 0) ∧
         (4 * s * c3 * P1 + P2 * P2 - 2 * A2 * A1 + 3 * A2 * A2 - 4 * c4 = 0)) := by decide

/-! ### Section 4: Theorem A34(1) Core (`v_ℓ(Φ'_ℓ(1)) = 1` & `M_5(u)` Irreducible Mod 3) -/

lemma two_mul_phiGeom_deriv_at_one (ℓ : ℕ) : 2 * ∑ k ∈ Finset.range ℓ, k = ℓ * (ℓ - 1) := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring

theorem phiGeom_deriv_at_one_val {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hodd : ℓ ≠ 2) :
    ℓ ∣ (∑ k ∈ Finset.range ℓ, k) ∧ ¬ (ℓ ^ 2 ∣ ∑ k ∈ Finset.range ℓ, k) := by
  have h2 := two_mul_phiGeom_deriv_at_one ℓ
  have hge3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hcop : Nat.Coprime 2 ℓ := (Nat.coprime_comm.mp <|
    (Nat.Prime.coprime_iff_not_dvd hℓ).mpr fun hd => hodd <| by
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2'
      · exact absurd h1 hℓ.ne_one
      · exact h2')
  refine ⟨hcop.symm.dvd_of_dvd_mul_left ⟨ℓ - 1, h2⟩, fun ⟨t, ht⟩ => ?_⟩
  have hmul : ℓ * (2 * ℓ * t) = ℓ * (ℓ - 1) := by rw [← h2, ht]; ring
  have hcancel : 2 * ℓ * t = ℓ - 1 := Nat.eq_of_mul_eq_mul_left hℓ.pos hmul
  rcases eq_or_ne t 0 with rfl | ht0
  · omega
  · have : 2 * ℓ ≤ 2 * ℓ * t := Nat.le_mul_of_pos_right (2 * ℓ) (Nat.pos_of_ne_zero ht0); omega

theorem M5_no_root_mod3 :
    ∀ u : ZMod 3, 256 * u ^ 3 - 565 * u ^ 2 + 450 * u - 125 ≠ 0 := by decide

end OddPerfect.Paper.Cyclotomic3D
