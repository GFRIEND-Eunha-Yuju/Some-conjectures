import Mathlib.NumberTheory.NumberField.Discriminant.Defs

namespace Q478.Arith

open NumberField Module

/-- Reindex the given family by the integral basis. Its integer coordinate
matrix has determinant whose square is the discriminant ratio. -/
theorem discr_sq_mul_of_integral_basis {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ z : ℤ, Algebra.discr ℚ b = (z : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
  let e := b.indexEquiv (integralBasis K)
  let v : Free.ChooseBasisIndex ℤ (RingOfIntegers K) → RingOfIntegers K :=
    fun j => ⟨b (e.symm j), hb (e.symm j)⟩
  let M := (RingOfIntegers.basis K).toMatrix v
  have hM : (algebraMap ℤ ℚ).mapMatrix M =
      (integralBasis K).toMatrix (b ∘ e.symm) := by
    ext i j
    exact (integralBasis_repr_apply K (v j) i).symm
  refine ⟨M.det, ?_⟩
  have hdet : (M.det : ℚ) = ((integralBasis K).toMatrix (b ∘ e.symm)).det := by
    change algebraMap ℤ ℚ M.det = _
    rw [RingHom.map_det, hM]
  rw [hdet, NumberField.coe_discr, ← Algebra.discr_of_matrix_vecMul,
    Basis.toMatrix_map_vecMul, Algebra.discr_reindex]

end Q478.Arith
