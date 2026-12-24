import OAI.NumberTheory.ABC.Effective.Main
import V79Unconditional.MultiplierTransferOddPerfectV79

/-! Import the effective abc theorem and instantiate the multiplier proof. -/

open scoped BigOperators

namespace V79Unconditional

/-- Specializing literal upstream `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`
at `δ = 1 / 1000` unconditionally discharges `MultiplierTransfer.ABC1001` with
explicit positive constant `C = (OAI.NumberTheory.ABC.Effective.cutoff (1 / 1000)) ^ 1000`. -/
theorem oai_explicit_abc_discharges_ABC1001 : MultiplierTransfer.ABC1001 := by
  have hδ : (0 : ℝ) < (1 : ℝ) / 1000 := by norm_num
  have hcut_pos : 0 < OAI.NumberTheory.ABC.Effective.cutoff ((1 : ℝ) / 1000) := by
    unfold OAI.NumberTheory.ABC.Effective.cutoff
    exact Nat.pow_pos (by decide)
  refine ⟨(OAI.NumberTheory.ABC.Effective.cutoff ((1 : ℝ) / 1000)) ^ 1000,
    Nat.pow_pos hcut_pos, ?_⟩
  intro a b c ha hb hadd hcop
  have hreal := OAI.NumberTheory.ABC.Effective.explicit_abc_bound
    ((1 : ℝ) / 1000) hδ a b c ha hb hadd hcop
  have hpow : ((c : ℝ) ^ (1000 : ℕ)) ≤
      ((OAI.NumberTheory.ABC.Effective.cutoff ((1 : ℝ) / 1000) : ℝ) *
        (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + (1 : ℝ) / 1000)) ^ (1000 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg c) hreal 1000
  have hrhs :
      ((OAI.NumberTheory.ABC.Effective.cutoff ((1 : ℝ) / 1000) : ℝ) *
        (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + (1 : ℝ) / 1000)) ^ (1000 : ℕ) =
      (((OAI.NumberTheory.ABC.Effective.cutoff ((1 : ℝ) / 1000)) ^ 1000 : ℕ) : ℝ) *
        ((OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1001 : ℕ)) := by
    rw [mul_pow,
      ← Real.rpow_natCast ((OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + (1 : ℝ) / 1000)) 1000,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hexp : (1 + (1 : ℝ) / 1000) * (1000 : ℕ) = (1001 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast, Nat.cast_pow]
  rw [hrhs] at hpow
  have hnat : c ^ 1000 ≤
      (OAI.NumberTheory.ABC.Effective.cutoff ((1 : ℝ) / 1000)) ^ 1000 *
        (OAI.NumberTheory.ABC.radical (a * b * c)) ^ 1001 := by
    exact_mod_cast hpow
  simpa [OAI.NumberTheory.ABC.radical] using hnat

/-- The prime-divisor bound with the explicit abc input discharged. -/
theorem odd_perfect_five_sixteenths_unconditional :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 0 < N → N % 2 = 1 → Nat.Perfect N →
      ∀ P : ℕ, P.Prime → P ∣ N → P ^ 16 ≤ K * N ^ 5 :=
  MultiplierTransferGlobal.conditional_odd_perfect_five_sixteenths
    oai_explicit_abc_discharges_ABC1001

/-- Full prime-multiplier transfer target discharged directly from `openai/math` `explicit_abc_bound`. -/
theorem prime_multiplier_transfer_unconditional :
    MultiplierTransfer.PrimeMultiplierTransferTarget :=
  MultiplierTransferGlobal.abc1001_prime_multiplier_transfer
    oai_explicit_abc_discharges_ABC1001

#check @oai_explicit_abc_discharges_ABC1001
#check @odd_perfect_five_sixteenths_unconditional
#check @prime_multiplier_transfer_unconditional

#print axioms oai_explicit_abc_discharges_ABC1001
#print axioms odd_perfect_five_sixteenths_unconditional
#print axioms prime_multiplier_transfer_unconditional

end V79Unconditional
