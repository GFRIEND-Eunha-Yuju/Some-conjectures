import TestPower60BranchSurvive
import TestPower60TorsionEtale
import OAI.NumberTheory.Transcendence.Geo.Log.FormsBC
import OAI.NumberTheory.Transcendence.Geo.Log.WedgeSh

noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Étale pullback of ordinary differential forms has trivial correction
line, in every exterior degree. -/
theorem etale_jacobian {X Y : Scheme.{0}} (f : X ⟶ Sp ℂ) [Smooth f]
    (p : Y ⟶ X) [Etale p] (d : ℕ) :
    Nonempty (((p.map𝒪.pullMod (TopExterior f d)).twist (1 : Y.Line)).Equiv
      (TopExterior (p ≫ f) d)) := by
  rw [ModSh.twist_one]
  let a := (cotangent.familyMap (p := p) (f := f) (g := p ≫ f) (q := 𝟙 (Sp ℂ))
    (Category.comp_id _).symm).allows
  have bc : (a.pieceMap d).IsBC := by
    intro y
    exact (Diff.OmegaBC.mk (a y) (cotangent.isBC_mapOver (p := p) (f := f) rfl y)).piece d
  let e := (cotangent.family f).diff.exteriorPiece d
  have h := ((a.pieceMap d).precomp_isBC_iff e.toHom (fun y ↦ (e (p y)).bijective)).mpr bc
  exact ⟨((p.map𝒪.isBC_unitMod (TopExterior f d)).liftEquiv h).trans
    ((cotangent.family (p ≫ f)).diff.exteriorPiece d).symm⟩

#check etale_jacobian
#print axioms etale_jacobian
end Q478.Power60
