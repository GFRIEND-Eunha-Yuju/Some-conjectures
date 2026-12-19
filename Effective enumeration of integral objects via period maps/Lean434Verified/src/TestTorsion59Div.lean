import TestTorsion59Flat
import TestGeneric59
import TestWall58Obstruction

/-! Torsion for arbitrary divisor sheaves on a finite étale cover of a smooth
birational model over the affine base. The scalar action comes from the actual
composite projection, not from a chosen presentation of the cohomology group. -/
noncomputable section
namespace Q478.Torsion59
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Principal58
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
  [Smooth Y.variety.structural]
  (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
    [IsFinite p] [Etale p] (hstruct : W.structural = p ≫ Y.variety.structural)
include hstruct

theorem killed_div (D : WeilDivisor W.scheme) (j : ℕ) (hj : 0 < j) :
    letI := (divMod W hw D).scalar ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ).spSections
    ∀ a : (divMod W hw D).H j, ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧ r • a = 0 := by
  have : Smooth W.structural := by rw [hstruct]; infer_instance
  have hq : (divMod W hw D).QC := fun x ↦ (line W hw D (smooth_equation W D) x).qcAt
  exact killed _ (Generic59.affine_generic Y p) hq (Int.natCast_pos.mpr hj)

#print axioms killed_div
end Q478.Torsion59
