import Mathlib

namespace Q476.Growth

variable {K : Type*} [Field K] [NumberField K]

/-- Integral coefficients of the characteristic polynomial of multiplication by
an element supply a monic integer polynomial annihilating that element. -/
theorem isIntegral_of_charpoly_coeff (x : K)
    (h : ∀ n : ℕ, ∃ z : ℤ,
      (z : ℚ) = (LinearMap.charpoly (Algebra.lmul ℚ K x)).coeff n) :
    IsIntegral ℤ x := by
  have lift : (Algebra.lmul ℚ K x).charpoly ∈ Polynomial.lifts (algebraMap ℤ ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, hz⟩ := h n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨p, hp, _, monic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic lift (LinearMap.charpoly_monic _)
  refine ⟨p, monic, ?_⟩
  change Polynomial.aeval x p = 0
  have tower : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K :=
    (IsScalarTower.algebraMap_eq ℤ ℚ K).symm
  rw [Polynomial.aeval_eq_aeval_map tower p x, hp]
  exact Algebra.aeval_self_charpoly_lmul (R := ℚ) x

/-- The coefficient test can be performed in any rational basis. -/
theorem isIntegral_of_leftMulMatrix_coeff {r : ℕ} (b : Module.Basis (Fin r) ℚ K)
    (x : K) (h : ∀ n : ℕ, ∃ z : ℤ,
      (z : ℚ) = (Algebra.leftMulMatrix b x).charpoly.coeff n) :
    IsIntegral ℤ x := by
  rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix] at h
  exact isIntegral_of_charpoly_coeff x h

end Q476.Growth
