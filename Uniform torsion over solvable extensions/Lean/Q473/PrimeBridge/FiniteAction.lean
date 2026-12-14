import Mathlib
import Q473.DepthBridge.Primary

/-!
Coordinates on the subgroup killed by a prime power give a matrix
representation. The coordinates need only be additive equivalences.
-/

namespace Q473.PrimeBridge

open Q473.DepthBridge

variable {Γ X N : Type*} [Group Γ] [AddCommGroup X] [DistribMulAction Γ X]
    {p n : ℕ}

private def actOnKilledBy (z : Γ) : killedBy X p n →+ killedBy X p n where
  toFun x := ⟨z • (x : X), by
    have hx : (p ^ n) • (x : X) = 0 := x.property
    change (p ^ n) • (z • (x : X)) = 0
    rw [smul_comm (p ^ n) z, hx, smul_zero]⟩
  map_zero' := by
    apply Subtype.ext
    exact smul_zero z
  map_add' := by
    intro x y
    apply Subtype.ext
    exact smul_add z (x : X) (y : X)

private def finiteCoordinateMap
    (e : killedBy X p n ≃+ (N → ZMod (p ^ n))) (z : Γ) :
    Module.End (ZMod (p ^ n)) (N → ZMod (p ^ n)) :=
  let f := e.toAddMonoidHom.comp ((actOnKilledBy z).comp e.symm.toAddMonoidHom)
  { toFun := f
    map_add' := map_add f
    map_smul' := by
      intro a v
      change f (a • v) = a • f v
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul] }

variable [Fintype N] [DecidableEq N]

/-- Matrix of the action on one level in the supplied coordinates. -/
noncomputable def finiteMatrix
    (e : killedBy X p n ≃+ (N → ZMod (p ^ n))) (z : Γ) :
    Matrix N N (ZMod (p ^ n)) :=
  LinearMap.toMatrix' (finiteCoordinateMap e z)

theorem finiteMatrix_apply
    (e : killedBy X p n ≃+ (N → ZMod (p ^ n))) (z : Γ)
    (x y : killedBy X p n) (h : z • (x : X) = (y : X)) :
    (finiteMatrix e z).mulVec (e x) = e y := by
  unfold finiteMatrix
  rw [LinearMap.toMatrix'_mulVec]
  change e (actOnKilledBy z (e.symm (e x))) = e y
  rw [e.symm_apply_apply]
  apply congrArg e
  apply Subtype.ext
  exact h

theorem finiteMatrix_one (e : killedBy X p n ≃+ (N → ZMod (p ^ n))) :
    finiteMatrix e (1 : Γ) = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  change (finiteMatrix e (1 : Γ)).mulVec (e x) =
    (1 : Matrix N N (ZMod (p ^ n))).mulVec (e x)
  rw [Matrix.one_mulVec]
  exact finiteMatrix_apply e (1 : Γ) x x (one_smul Γ (x : X))

theorem finiteMatrix_mul (e : killedBy X p n ≃+ (N → ZMod (p ^ n))) (z w : Γ) :
    finiteMatrix e (z * w) = finiteMatrix e z * finiteMatrix e w := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  change (finiteMatrix e (z * w)).mulVec (e x) =
    (finiteMatrix e z * finiteMatrix e w).mulVec (e x)
  rw [← Matrix.mulVec_mulVec,
    finiteMatrix_apply e w x (actOnKilledBy w x) rfl,
    finiteMatrix_apply e z (actOnKilledBy w x) (actOnKilledBy z (actOnKilledBy w x)) rfl]
  exact finiteMatrix_apply e (z * w) x _ (mul_smul z w (x : X))

end Q473.PrimeBridge
