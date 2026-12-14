import Q473.ModelBridge.BettiFactors
import Q473.PrimeBridge.CoordinateChange

noncomputable section
namespace Q473.ModelBridge
open Q473.PrimeBridge Q473.DepthBridge Q473.Variety

variable {N M V : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [AddCommGroup V] (b : V ≃ₗ[ℤ] (N → ℤ)) (c : V ≃ₗ[ℤ] (M → ℤ))

def rationalBasisChange : (N → ℚ) ≃ₗ[ℚ] (M → ℚ) where
  toFun := ((basisMatrix b c).map (Int.castRingHom ℚ)).mulVec
  invFun := ((basisMatrix c b).map (Int.castRingHom ℚ)).mulVec
  left_inv x := by
    rw [Matrix.mulVec_mulVec, cast_basisMatrix_inv_mul b c ℚ, Matrix.one_mulVec]
  right_inv x := by
    rw [Matrix.mulVec_mulVec, cast_basisMatrix_inv_mul c b ℚ, Matrix.one_mulVec]
  map_add' x y := by rw [Matrix.mulVec_add]
  map_smul' t x := by rw [Matrix.mulVec_smul]; rfl

theorem rational_intertwine {R : Type} [Ring R] (ρ : R →+* Module.End ℤ V)
    (a : R) (x : N → ℚ) :
    rationalBasisChange b c (Matrix.toLin' ((matrixAction ρ b a).map (fun z => (z : ℚ))) x) =
      Matrix.toLin' ((matrixAction ρ c a).map (fun z => (z : ℚ))) (rationalBasisChange b c x) := by
  have mul {J : Type} [Fintype J] (u : Matrix M J ℤ) (v : Matrix J N ℤ) :
      (u * v).map (Int.castRingHom ℚ) = u.map (Int.castRingHom ℚ) * v.map (Int.castRingHom ℚ) := by
    ext
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  change ((basisMatrix b c).map (Int.castRingHom ℚ)).mulVec
      (((matrixAction ρ b a).map (Int.castRingHom ℚ)).mulVec x) =
    ((matrixAction ρ c a).map (Int.castRingHom ℚ)).mulVec
      (((basisMatrix b c).map (Int.castRingHom ℚ)).mulVec x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mul, ← mul, basisMatrix_intertwine]

theorem poincare_of_betti_basis {K : Type} [Field K] {A : AbelianVariety K}
    (P : PullbackModel A (geometricSpec K).hom)
    (s : IsogenyFactors A P.variety)
    (H : RationalHomology (AlgebraicClosure K))
    (ρ : ↥(geometricEndRing A) →+* Module.End ℤ V)
    (t : BettiComparisonData P s H (fun a => matrixAction ρ b a)) :
    PoincareData A (fun a => matrixAction ρ c a) := by
  refine poincare_of_isogenies P s H
    ⟨t.ambient.trans (rationalBasisChange b c), t.factors, ?_, t.factor_map⟩
  intro a f hf x
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, t.ambient_map a f hf]
  exact rational_intertwine b c ρ a _

end Q473.ModelBridge
