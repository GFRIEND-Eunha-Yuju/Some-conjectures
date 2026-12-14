import Mathlib

/-! Base change of the rational homology of a simple factor. -/

noncomputable section
open scoped TensorProduct

namespace Q473.ModelBridge

variable {D : Type} [DivisionRing D] [CharZero D]

/-- The scalar extension of the left action of one quasi-endomorphism. -/
def factorAction (L V : Type) [Field L] [CharZero L] [AddCommGroup V]
    [Module ℚ V] [Module D V] [IsScalarTower ℚ D V] (d : D) :
    Module.End L (L ⊗[ℚ] V) :=
  LinearMap.baseChange L
    ({ toFun := fun v => d • v
       map_add' := fun v w => smul_add d v w
       map_smul' := by
         intro c v
         change d • (c • v) = c • (d • v)
         rw [← IsScalarTower.algebraMap_smul D c v,
           ← IsScalarTower.algebraMap_smul D c (d • v),
           ← mul_smul, ← mul_smul, Algebra.commutes] } : V →ₗ[ℚ] V)

@[simp] theorem factorAction_tmul (L V : Type) [Field L] [CharZero L] [AddCommGroup V]
    [Module ℚ V] [Module D V] [IsScalarTower ℚ D V] (d : D) (a : L) (v : V) :
    factorAction L V d (a ⊗ₜ[ℚ] v) = a ⊗ₜ[ℚ] (d • v) := rfl

variable {L V τ : Type} [Field L] [CharZero L] [AddCommGroup V]
    [Module ℚ V] [Module D V] [IsScalarTower ℚ D V] {s t : ℕ}

private def swapFactorIndices :
    (Fin t → τ → Matrix (Fin s) (Fin s) L) ≃ₗ[L]
      (τ → Fin t → Matrix (Fin s) (Fin s) L) where
  toFun x u r := x r u
  invFun x r u := x u r
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A left basis gives one regular module for each basis vector at each
embedding of the centre. Only the splitting of the algebra is an input. -/
def factorSplit (b : Module.Basis (Fin t) D V)
    (φ : (L ⊗[ℚ] D) ≃ₐ[L] (τ → Matrix (Fin s) (Fin s) L)) :
    (L ⊗[ℚ] V) ≃ₗ[L] (τ → Fin t → Matrix (Fin s) (Fin s) L) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L)
    (b.equivFun.restrictScalars ℚ)).trans
    ((TensorProduct.piRight ℚ L L (fun _ : Fin t => D)).trans
      ((LinearEquiv.piCongrRight (fun _ : Fin t => φ.toLinearEquiv)).trans swapFactorIndices))

theorem factorSplit_tmul (b : Module.Basis (Fin t) D V)
    (φ : (L ⊗[ℚ] D) ≃ₐ[L] (τ → Matrix (Fin s) (Fin s) L))
    (a : L) (v : V) (u : τ) (r : Fin t) :
    factorSplit b φ (a ⊗ₜ[ℚ] v) u r = φ (a ⊗ₜ[ℚ] (b.equivFun v r)) u := rfl

/-- Left multiplication in the division algebra becomes matrix
multiplication, with the same matrix for all basis vectors. -/
theorem factorSplit_smul (b : Module.Basis (Fin t) D V)
    (φ : (L ⊗[ℚ] D) ≃ₐ[L] (τ → Matrix (Fin s) (Fin s) L))
    (d : D) (x : L ⊗[ℚ] V) (u : τ) (r : Fin t) :
    factorSplit b φ (factorAction L V d x) u r =
      φ ((1 : L) ⊗ₜ[ℚ] d) u * factorSplit b φ x u r := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [factorAction_tmul, factorSplit_tmul, factorSplit_tmul,
      map_smul, Pi.smul_apply, smul_eq_mul]
    have hm : ((1 : L) ⊗ₜ[ℚ] d) * (a ⊗ₜ[ℚ] (b.equivFun v r)) =
        a ⊗ₜ[ℚ] (d * b.equivFun v r) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [← hm, map_mul, Pi.mul_apply]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy, mul_add]

end Q473.ModelBridge
