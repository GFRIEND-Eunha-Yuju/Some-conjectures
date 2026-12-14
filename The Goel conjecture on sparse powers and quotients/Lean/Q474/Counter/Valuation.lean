import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Q474.Counter.Descent

/-! Section 7. The normalization of a finite place in Mathlib. -/

namespace Q474.Counter

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The multiplicative value `exp (-1)` means additive order one. -/
theorem mem_notMem_sq_of_intValuation (v : HeightOneSpectrum R) {x : R}
    (h : v.intValuation x = WithZero.exp (-1 : ℤ)) :
    x ∈ v.asIdeal ∧ x ∉ v.asIdeal ^ 2 := by
  constructor
  · rw [← v.intValuation_lt_one_iff_mem, h, WithZero.exp_lt_one_iff]
    decide
  · change ¬ x ∈ v.asIdeal ^ 2
    rw [← v.intValuation_le_pow_iff_mem, h, WithZero.exp_le_exp]
    decide

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem mem_notMem_sq_of_valuation (v : HeightOneSpectrum R) {x : R}
    (h : v.valuation K (algebraMap R K x) = WithZero.exp (-1 : ℤ)) :
    x ∈ v.asIdeal ∧ x ∉ v.asIdeal ^ 2 := by
  rw [v.valuation_of_algebraMap] at h
  exact mem_notMem_sq_of_intValuation v h

/-- An order-one place of the fraction field above a rational integer
produces a rational prime dividing that integer exactly once. -/
theorem exists_prime_dvd_once_of_valuation (v : HeightOneSpectrum R) {z : ℤ}
    (h : v.valuation K (z : K) = WithZero.exp (-1 : ℤ)) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ z ∧ ¬ (p : ℤ) ^ 2 ∣ z := by
  have hcast : v.valuation K (algebraMap R K (z : R)) = WithZero.exp (-1 : ℤ) := by
    rw [map_intCast]
    exact h
  obtain ⟨h₁, h₂⟩ := mem_notMem_sq_of_valuation v hcast
  letI : v.asIdeal.IsPrime := v.isPrime
  exact exists_prime_dvd_once (P := v.asIdeal) (z := z) h₁ h₂

theorem not_perfect_power_of_valuation (v : HeightOneSpectrum R) {z : ℤ}
    (h : v.valuation K (z : K) = WithZero.exp (-1 : ℤ)) :
    ¬ (∃ d : ℕ, 2 ≤ d ∧ ∃ b : ℤ, z = b ^ d) := by
  obtain ⟨p, hp, h₁, h₂⟩ := exists_prime_dvd_once_of_valuation v h
  exact not_perfect_power_of_prime_dvd_once hp h₁ h₂

end Q474.Counter
