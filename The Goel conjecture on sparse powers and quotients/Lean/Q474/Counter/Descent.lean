import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Section 7. Descent of a prime divisor of multiplicity one. -/

namespace Q474.Counter

/-- In a ring of integers the two membership conditions say that the
normalized valuation at the given prime ideal is one. The descent itself
only uses the characteristic of the quotient by the prime ideal. -/
theorem exists_prime_dvd_once {R : Type*} [CommRing R] {P : Ideal R} [P.IsPrime]
    {z : ℤ} (h : (z : R) ∈ P) (h₂ : (z : R) ∉ P ^ 2) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ z ∧ ¬ (p : ℤ) ^ 2 ∣ z := by
  obtain ⟨p, hp⟩ := CharP.exists (R ⧸ P)
  have contraction (x : ℤ) : (x : R) ∈ P ↔ (p : ℤ) ∣ x := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff (R ⧸ P) p]
  have hdvd := (contraction z).mp h
  have hprime : p.Prime := by
    apply CharP.char_prime_of_ne_zero (R ⧸ P)
    intro heq
    have hz : z = 0 := by simpa [heq] using hdvd
    apply h₂
    rw [hz, Int.cast_zero]
    exact (P ^ 2 : Ideal R).zero_mem
  refine ⟨p, hprime, hdvd, ?_⟩
  rintro ⟨k, hk⟩
  apply h₂
  rw [hk, Int.cast_mul, Int.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ((contraction (p : ℤ)).mpr dvd_rfl) 2)

/-- One prime divisor of multiplicity one excludes all exponents at once. -/
theorem not_perfect_power_of_prime_dvd_once {z : ℤ} {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∣ z) (h₂ : ¬ (p : ℤ) ^ 2 ∣ z) :
    ¬ (∃ d : ℕ, 2 ≤ d ∧ ∃ b : ℤ, z = b ^ d) := by
  rintro ⟨d, hd, b, rfl⟩
  have hb : (p : ℤ) ∣ b := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h
  exact h₂ ((pow_dvd_pow_of_dvd hb 2).trans (pow_dvd_pow b hd))

end Q474.Counter
