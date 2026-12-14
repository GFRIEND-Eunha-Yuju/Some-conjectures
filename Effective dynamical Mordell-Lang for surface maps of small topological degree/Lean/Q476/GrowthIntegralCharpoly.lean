import Mathlib

namespace Q476.Growth

open NumberField

/-- In every rational basis, multiplication by an algebraic integer has
characteristic polynomial with integer coefficients. -/
theorem integral_charpoly {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (b : Module.Basis (Fin r) ℚ K) {x : K} (hx : IsIntegral ℤ x) :
    ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (Algebra.leftMulMatrix b x).charpoly.coeff i := by
  classical
  let y : 𝓞 K := ⟨x, hx⟩
  have changeBasis : (Algebra.leftMulMatrix b x).charpoly =
      (Algebra.leftMulMatrix (integralBasis K) x).charpoly := by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  have localize :
      (Algebra.leftMulMatrix (RingOfIntegers.basis K) y).map (algebraMap ℤ ℚ) =
        Algebra.leftMulMatrix (integralBasis K) x :=
    Algebra.map_leftMulMatrix_localization ℤ (S := 𝓞 K) (Rₘ := ℚ) (Sₘ := K)
      (nonZeroDivisors ℤ) (RingOfIntegers.basis K) y
  intro i
  refine ⟨(Algebra.leftMulMatrix (RingOfIntegers.basis K) y).charpoly.coeff i, ?_⟩
  rw [changeBasis, ← localize, Matrix.charpoly_map, Polynomial.coeff_map] <;> rfl

end Q476.Growth
