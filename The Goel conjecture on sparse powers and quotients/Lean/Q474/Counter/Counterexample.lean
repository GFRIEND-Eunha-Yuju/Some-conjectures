import Q474.Counter.MultiplierTail
import Mathlib.Data.Nat.Prime.Int

/-! The original-polynomial version of the Hadamard assertion fails. -/

namespace Q474.Counter
open IsDedekindDomain Q474.Arithmetic Polynomial

theorem aboveTwo_singleton :
    ∃ v : HeightOneSpectrum ℤ, aboveTwo = {v} ∧ v.asIdeal = Ideal.span {(2 : ℤ)} := by
  have hn : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≠ ⊥ :=
    Submodule.span_singleton_eq_bot.mp.mt (by decide : (2 : ℤ) ≠ 0)
  have hp : (Ideal.span {(2 : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(2 : ℤ)}, hp, hn⟩
  refine ⟨v, Set.ext fun u => ?_, rfl⟩
  rw [Set.mem_singleton_iff]
  constructor
  · intro hu
    apply HeightOneSpectrum.ext
    exact ((hp.isMaximal hn).eq_of_le u.isPrime.ne_top
      (Ideal.dvd_iff_le.mp (Ideal.dvd_span_singleton.mpr hu))).symm
  · rintro rfl
    exact Ideal.subset_span (Set.mem_singleton _)

theorem originalPolynomial_ne_zero (second : Bool) : originalPolynomial second ≠ 0 := by
  intro h
  have h₀ := originalPolynomial_eval second 0
  rw [h, eval_zero] at h₀
  cases second <;> norm_num [originalCoefficient] at h₀

theorem multiplier_counterexample :
    aboveTwo.Finite ∧ Function.Injective originalRoot ∧
    (∀ i, originalPolynomial i ≠ 0) ∧
    (∀ v : AbsoluteValue ℚ ℝ, v (originalRoot false : ℚ) = v (originalRoot true : ℚ)) ∧
    (∀ N, ∃ n : ℕ, N < n ∧ Even n ∧ denominator n ≠ 0 ∧
      numerator n / denominator n ∈ aboveTwo.integer ℚ) ∧
    (∀ second : Bool, ∀ M N k : ℕ, ∀ P : Fin k → ℚ[X], ∀ b : Fin k → ℚˣ,
      ¬ ∀ m ≥ N, (originalPolynomial second).eval ((2 * m : ℕ) : ℚ) ^ M *
        numerator (2 * m) = denominator (2 * m) * polynomialSequence Finset.univ P b m) ∧
    (∀ m : ℕ, (m : ℚ) * numerator (2 * m) = denominator (2 * m) * (1 / 2)) := by
  refine ⟨aboveTwo_finite, originalRoot_injective, originalPolynomial_ne_zero,
    roots_same_modulus, unbounded_integer_hits, ?_, merged_multiplier_works⟩
  intro second M N k P b
  simp only [originalPolynomial_eval]
  exact original_multiplier_list_fails second M N Finset.univ P b

end Q474.Counter
