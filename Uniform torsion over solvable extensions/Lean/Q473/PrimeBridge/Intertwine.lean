import Q473.PrimeBridge.CoordinateChange

/-! Transport the integral endomorphism action on every positive torsion layer. -/

namespace Q473.PrimeBridge

open Q473.DepthBridge Q473.ModelBridge

/-- The coordinate change on torsion intertwines the two integral models
of the same endomorphism, reduced modulo the given power. -/
theorem changeCoordinates_intertwine {N M H X R : Type}
    [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [Ring R] [AddCommGroup H] [AddCommGroup X] {p : ℕ}
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (N → ℤ)) (c : H ≃ₗ[ℤ] (M → ℤ))
    (E : LayerCoordinates p N X) (f : R) (n : ℕ) (hn : 0 < n) (x y : killedBy X p n)
    (h : ((matrixAction ρ b f).map (Int.castRingHom (ZMod (p ^ n)))).mulVec
      (E.coord n hn x) = E.coord n hn y) :
    ((matrixAction ρ c f).map (Int.castRingHom (ZMod (p ^ n)))).mulVec
      ((changeCoordinates b c E).coord n hn x) = (changeCoordinates b c E).coord n hn y := by
  have cast_mul {J : Type} [Fintype J] (A : Matrix M J ℤ) (B : Matrix J N ℤ) :
      (A * B).map (Int.castRingHom (ZMod (p ^ n))) =
        A.map (Int.castRingHom (ZMod (p ^ n))) * B.map (Int.castRingHom (ZMod (p ^ n))) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [changeCoordinates_apply b c E n hn x, changeCoordinates_apply b c E n hn y,
    ← h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← cast_mul (matrixAction ρ c f) (basisMatrix b c),
    ← cast_mul (basisMatrix b c) (matrixAction ρ b f), basisMatrix_intertwine ρ b c f]

end Q473.PrimeBridge
