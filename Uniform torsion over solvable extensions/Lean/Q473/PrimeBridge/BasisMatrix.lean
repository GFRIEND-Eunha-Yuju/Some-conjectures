import Q473.ModelBridge.Coordinates

/-! Integral coordinate changes between lattice models. -/

noncomputable section

namespace Q473.PrimeBridge

open Q473.ModelBridge

variable {N M P H : Type} [AddCommGroup H] [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]

/-- The matrix taking coordinates in the first basis to coordinates in the second. -/
def basisMatrix (b : H ≃ₗ[ℤ] (N → ℤ)) (c : H ≃ₗ[ℤ] (M → ℤ)) : Matrix M N ℤ :=
  LinearMap.toMatrix' (b.symm.trans c).toLinearMap

theorem basisMatrix_mulVec (b : H ≃ₗ[ℤ] (N → ℤ)) (c : H ≃ₗ[ℤ] (M → ℤ)) (v : H) :
    (basisMatrix b c).mulVec (b v) = c v := by
  rw [basisMatrix, LinearMap.toMatrix'_mulVec]
  simp

theorem basisMatrix_mul (b : H ≃ₗ[ℤ] (N → ℤ)) (c : H ≃ₗ[ℤ] (M → ℤ))
    (d : H ≃ₗ[ℤ] (P → ℤ)) :
    basisMatrix c d * basisMatrix b c = basisMatrix b d := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨v, rfl⟩ := b.surjective x
  rw [← Matrix.mulVec_mulVec, basisMatrix_mulVec, basisMatrix_mulVec, basisMatrix_mulVec]

theorem basisMatrix_self (b : H ≃ₗ[ℤ] (N → ℤ)) : basisMatrix b b = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨v, rfl⟩ := b.surjective x
  rw [basisMatrix_mulVec, Matrix.one_mulVec]

theorem basisMatrix_inv_mul (b : H ≃ₗ[ℤ] (N → ℤ)) (c : H ≃ₗ[ℤ] (M → ℤ)) :
    basisMatrix c b * basisMatrix b c = 1 := by
  rw [basisMatrix_mul, basisMatrix_self]

/-- The integral representation intertwines every change of basis. -/
theorem basisMatrix_intertwine {R : Type*} [Ring R] (ρ : R →+* Module.End ℤ H)
    (b : H ≃ₗ[ℤ] (N → ℤ)) (c : H ≃ₗ[ℤ] (M → ℤ)) (x : R) :
    basisMatrix b c * matrixAction ρ b x = matrixAction ρ c x * basisMatrix b c := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  obtain ⟨v, rfl⟩ := b.surjective y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrixAction_mulVec,
    basisMatrix_mulVec, basisMatrix_mulVec, matrixAction_mulVec]

end Q473.PrimeBridge
