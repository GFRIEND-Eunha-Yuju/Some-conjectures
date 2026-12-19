import TestSeven55Sharp
import TestSeven54Locus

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
open Filter Topology OAI.NumberTheory.Transcendence.Analytic
open Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Twelve.LegendreProduct
open PolarizedOrbit (integralSp)
open Positive.TheoremSix Seven54
open private transfer from TestSeven53Siegel

/-! # Original maps, lifting loci and fibres on the place-open charts
The maps here are exactly those used to construct `surface_period` and
`cone_period`. The two composites concern the original smooth models. -/

abbrev surfaceBranch := surfaceChart.hom.an surface_chart_over (sx PeriodJoint.quarterUnit)
abbrev coneBranch := coneChart.hom.an cone_chart_over (cx PeriodJoint.quarterUnit)

abbrev surfaceResolved := surfaceChart.hom.an surface_chart_over ∘ Fibre.normalize
abbrev coneResolved := coneChart.hom.an cone_chart_over ∘ PeriodJoint.down

theorem open_period_maps :
    PeriodMap surfaceResolved newSurfaceMap surfaceBranch ∧
    PeriodMap coneResolved newConeMap coneBranch := by
  unfold surfaceResolved coneResolved surfaceBranch coneBranch
  rw [surface_factor, cone_factor]
  refine ⟨transfer atlas_period_maps.1 surfaceForward surfaceBack ?_ ?_
      surfaceEquiv.apply_symm_apply surfaceEquiv.injective,
    transfer atlas_period_maps.2 coneForward coneBack ?_ ?_
      coneEquiv.apply_symm_apply coneEquiv.injective⟩
  · exact surfaceCompare.hom.regAt_an surface_compat.1
  · exact surfaceCompare.inv.regAt_an (by
      rw [← surface_compat.1, Iso.inv_hom_id_assoc])
  · exact coneCompare.hom.regAt_an cone_compat.1
  · exact coneCompare.inv.regAt_an (by
      rw [← cone_compat.1, Iso.inv_hom_id_assoc])

def openSurfacePure := siegelOrbit 2 ∘ newSurfaceMap
def openConePure := siegelOrbit 3 ∘ newConeMap

theorem open_pure_loci :
    (∀ x : surfaceOpenJ.obj.ratPt, (∃ b : surfaceOpenJ.obj.ratPt → PureDomain 2,
      HolAt b x ∧ ∀ᶠ t in 𝓝 x, b t ∈ openSurfacePure t) ↔ x ≠ surfaceBranch) ∧
    (∀ x : coneOpenJ.obj.ratPt, (∃ b : coneOpenJ.obj.ratPt → PureDomain 3,
      HolAt b x ∧ ∀ᶠ t in 𝓝 x, b t ∈ openConePure t) ↔ x ≠ coneBranch) :=
  ⟨fun x ↦ (lift_iff_pure newSurfaceMap x).symm.trans (open_period_maps.1.locus x),
   fun x ↦ (lift_iff_pure newConeMap x).symm.trans (open_period_maps.2.locus x)⟩

theorem open_pure_maps :
    ((∀ c, (openSurfacePure ⁻¹' {c}).Finite) ∧
      ∀ u, openSurfacePure (surfaceOpenJ.source u) = openSurfacePure (surfaceOpenJ.target u)) ∧
    ((∀ c, (openConePure ⁻¹' {c}).Finite) ∧
      ∀ u, openConePure (coneOpenJ.source u) = openConePure (coneOpenJ.target u)) :=
  ⟨⟨fibres finite_invariant.1.1, fun u ↦ congrArg (siegelOrbit 2) (finite_invariant.1.2 u)⟩,
    fibres finite_invariant.2.1, fun u ↦ congrArg (siegelOrbit 3) (finite_invariant.2.2 u)⟩

theorem open_pure_composites :
    openSurfacePure ∘ surfaceResolved = surfacePure ∘ surfaceDown ∧
    openConePure ∘ coneResolved = conePure ∘ coneDown :=
  ⟨congrArg (siegelOrbit 2 ∘ ·) same_composites.1, congrArg (siegelOrbit 3 ∘ ·) same_composites.2⟩

theorem open_pure_lifts :
    Pure.AfterResolution (ρ := pY ℂ) (s := Sp.pt (RingHom.id ℂ))
      (weightOne 2) (complexify 2) (integralSp 2) (integral_isometric 2)
      (openSurfacePure ∘ surfaceResolved) ∧
    Pure.AfterResolution (ρ := Glue.blowdown ≫ πX) (s := Sp.pt (RingHom.id ℂ))
      (weightOne 3) (complexify 3) (integralSp 3) (integral_isometric 3)
      (openConePure ∘ coneResolved) := by
  rw [open_pure_composites.1, open_pure_composites.2]
  exact original_pure_lifts

theorem open_pure_fibres :
    (∀ c, ((openSurfacePure ∘ surfaceResolved) ⁻¹' {c}).Finite) ∧
    ¬ ((openConePure ∘ coneResolved) ⁻¹'
      {siegelOrbit 3 (PeriodJoint.siegel ComplexFibre.branchPoint)}).Countable := by
  rw [open_pure_composites.1, open_pure_composites.2]
  exact original_pure_fibres

end Q478.TheoremSeven.Seven55
end
