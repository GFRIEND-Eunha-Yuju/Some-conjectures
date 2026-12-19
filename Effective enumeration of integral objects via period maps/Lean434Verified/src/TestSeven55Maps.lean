import TestSeven55Fibre

noncomputable section
namespace Q478.TheoremSeven.Seven55
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Cone.QuotientModel
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44 Seven53
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Twelve.LegendreProduct
open Q478.Twelve.LegendreProduct.PolarizedOrbit (SiegelTarget)

/-! # The same original Siegel functions on the actual place-open atlases -/

private theorem over_inv {X Y B : Scheme.{0}} {u : X ⟶ B} {v : Y ⟶ B}
    (e : X ≅ Y) (h : e.hom ≫ v = u) : e.inv ≫ u = v := by
  rw [← h,Iso.inv_hom_id_assoc]

def surfaceBack : surfaceOpenJ.obj.ratPt → surfaceJ.obj.ratPt :=
  surfaceCompare.inv.an (over_inv surfaceCompare surface_compat.1)

def coneBack : coneOpenJ.obj.ratPt → coneJ.obj.ratPt :=
  coneCompare.inv.an (over_inv coneCompare cone_compat.1)

def surfaceForward : surfaceJ.obj.ratPt → surfaceOpenJ.obj.ratPt :=
  surfaceCompare.hom.an surface_compat.1

def coneForward : coneJ.obj.ratPt → coneOpenJ.obj.ratPt :=
  coneCompare.hom.an cone_compat.1

def surfaceEquiv : surfaceOpenJ.obj.ratPt ≃ surfaceJ.obj.ratPt where
  toFun := surfaceBack
  invFun := surfaceForward
  left_inv x := by
    apply Subtype.ext; apply Scheme.pt.ext
    change (x.val.hom ≫ surfaceCompare.inv) ≫ surfaceCompare.hom = x.val.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  right_inv x := by
    apply Subtype.ext; apply Scheme.pt.ext
    change (x.val.hom ≫ surfaceCompare.hom) ≫ surfaceCompare.inv = x.val.hom
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

def coneEquiv : coneOpenJ.obj.ratPt ≃ coneJ.obj.ratPt where
  toFun := coneBack
  invFun := coneForward
  left_inv x := by
    apply Subtype.ext; apply Scheme.pt.ext
    change (x.val.hom ≫ coneCompare.inv) ≫ coneCompare.hom = x.val.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  right_inv x := by
    apply Subtype.ext; apply Scheme.pt.ext
    change (x.val.hom ≫ coneCompare.hom) ≫ coneCompare.inv = x.val.hom
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

def newSurfaceMap : surfaceOpenJ.obj.ratPt → SiegelTarget 2 := surfaceMap ∘ surfaceBack
def newConeMap : coneOpenJ.obj.ratPt → SiegelTarget 3 := coneMap ∘ coneBack

theorem finite_invariant :
    ((∀ c, (newSurfaceMap ⁻¹' {c}).Finite) ∧
      ∀ a, newSurfaceMap (surfaceOpenJ.source a) = newSurfaceMap (surfaceOpenJ.target a)) ∧
    ((∀ c, (newConeMap ⁻¹' {c}).Finite) ∧
      ∀ a, newConeMap (coneOpenJ.source a) = newConeMap (coneOpenJ.target a)) := by
  refine ⟨⟨fun c ↦ ?_, fun _ ↦ rfl⟩, fun c ↦ ?_, fun _ ↦ rfl⟩
  · change (surfaceEquiv ⁻¹' (surfaceMap ⁻¹' {c})).Finite
    exact (finite_and_invariant.1.1 c).preimage surfaceEquiv.injective.injOn
  · change (coneEquiv ⁻¹' (coneMap ⁻¹' {c})).Finite
    exact (finite_and_invariant.2.1 c).preimage coneEquiv.injective.injOn

def surfaceChart := surfaceIso.trans surfaceCompare
def coneChart := coneIso.trans coneCompare

theorem surface_chart_over : surfaceChart.hom ≫ surfaceOpenJ.obj.π = pX ℂ := by
  change (surfaceIso.hom ≫ surfaceCompare.hom) ≫ surfaceOpenJ.obj.π = _
  rw [Category.assoc, surface_compat.1]; exact surface_over.1

theorem cone_chart_over : coneChart.hom ≫ coneOpenJ.obj.π = πX := by
  change (coneIso.hom ≫ coneCompare.hom) ≫ coneOpenJ.obj.π = _
  rw [Category.assoc, cone_compat.1]; exact cone_over.1

theorem surface_factor : surfaceChart.hom.an surface_chart_over = surfaceForward ∘ surfaceToAtlas := by
  funext x; apply Subtype.ext; apply Scheme.pt.ext
  exact (Category.assoc x.val.hom surfaceIso.hom surfaceCompare.hom).symm

theorem cone_factor : coneChart.hom.an cone_chart_over = coneForward ∘ coneToAtlas := by
  funext x; apply Subtype.ext; apply Scheme.pt.ext
  exact (Category.assoc x.val.hom coneIso.hom coneCompare.hom).symm

theorem same_composites :
    newSurfaceMap ∘ (surfaceChart.hom.an surface_chart_over ∘ Fibre.normalize) = surfaceMap ∘ surfaceDown ∧
    newConeMap ∘ (coneChart.hom.an cone_chart_over ∘ PeriodJoint.down) = coneMap ∘ coneDown := by
  rw [surface_factor, cone_factor]
  exact ⟨funext fun t ↦ congrArg surfaceMap (surfaceEquiv.apply_symm_apply (surfaceDown t)),
    funext fun t ↦ congrArg coneMap (coneEquiv.apply_symm_apply (coneDown t))⟩

end Q478.TheoremSeven.Seven55
end
