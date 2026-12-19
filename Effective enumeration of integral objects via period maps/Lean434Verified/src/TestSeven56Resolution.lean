import TestCone55Place

noncomputable section
namespace Q478.TheoremSeven.Seven56
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44
open Seven53 Seven54 Seven55 Cone55
open scoped Classical TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Twelve.LegendreProduct
open PolarizedOrbit (integralSp)
open Positive.TheoremSix
open Filter Topology OAI.NumberTheory.Transcendence.Analytic
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Divisorial

/-! Transport the actual two morphisms, not merely the existence of a model
in `SevenPeriod`. These are also the morphisms defining the analytic maps
and (for the threefold) the model on which the sharp discrepancy is tested. -/

abbrev surfaceR := π ℂ ≫ surfaceChart.hom
abbrev coneR := Index.f ≫ coneChart.hom

theorem surfaceR_over : surfaceR ≫ surfaceOpenJ.obj.π = pY ℂ := by
  rw [surfaceR, Category.assoc, surface_chart_over, Fibre.complex_resolution.over]

theorem coneR_over : coneR ≫ coneOpenJ.obj.π = Glue.blowdown ≫ πX := by
  rw [coneR, Category.assoc, cone_chart_over]

theorem same_analytic_arrows :
    surfaceR.an surfaceR_over = surfaceResolved ∧ coneR.an coneR_over = coneResolved := by
  exact ⟨(π ℂ).an_comp Fibre.complex_resolution.over surfaceChart.hom surface_chart_over,
    Glue.blowdown.an_comp rfl coneChart.hom cone_chart_over⟩

private theorem surface_birational : Scheme.BirationalOver (π ℂ) (𝟙 _) := by
  let h := Fibre.complex_resolution
  have := h.iso
  let a : Scheme.PartialIso (Resolution.YSpec ℂ) (XSpec ℂ) :=
    { source := π ℂ ⁻¹ᵁ isoOpen ℂ
      target := isoOpen ℂ
      dense_source := h.denseSource
      dense_target := h.denseTarget
      iso := asIso (π ℂ ∣_ isoOpen ℂ) }
  refine ⟨a,?_⟩
  change (π ℂ ∣_ isoOpen ℂ) ≫ (isoOpen ℂ).ι ≫ 𝟙 _ = _
  rw [Category.comp_id, morphismRestrict_ι]

theorem actual_resolutions :
    (IsIntegral (Resolution.YSpec ℂ) ∧ Smooth (pY ℂ) ∧ IsFinite surfaceR ∧ IsProper surfaceR ∧
      Surjective surfaceR ∧ Scheme.BirationalOver surfaceR (𝟙 _)) ∧
    (IsIntegral Index.Y ∧ Smooth (Glue.blowdown ≫ πX) ∧ IsProper coneR ∧
      Surjective coneR ∧ Scheme.BirationalOver coneR (𝟙 _)) := by
  let h := Fibre.complex_resolution
  have := h.smoothSource
  have := h.finite
  have := h.proper
  have := h.surjective
  have : IsProper Index.f := Glue.proper_blowdown
  have : Surjective Index.f := Glue.surjective_blowdown
  refine ⟨⟨h.integralSource,SmoothOfRelativeDimension.smooth 2 _,?_,?_,?_,
    birational_comp _ _ surface_birational⟩,
    normal_model_integral Index.f Glue.birational_blowdown resolution_nnNormal,
    (Glue.smooth_glued smoothN_πY).smooth,?_,?_,birational_comp _ _ Glue.birational_blowdown⟩
  all_goals first | (unfold surfaceR; infer_instance) | (unfold coneR; infer_instance)

/-- The lifted weight-one orbits are pulled back along exactly the
analytifications of the two morphisms in `actual_resolutions`. -/
theorem lift_and_fibres :
    (Pure.AfterResolution (ρ := pY ℂ) (s := Sp.pt (RingHom.id ℂ))
      (weightOne 2) (complexify 2) (integralSp 2) (integral_isometric 2)
      (openSurfacePure ∘ surfaceR.an surfaceR_over) ∧
      ∀ c, ((openSurfacePure ∘ surfaceR.an surfaceR_over) ⁻¹' {c}).Finite) ∧
    (Pure.AfterResolution (ρ := Glue.blowdown ≫ πX) (s := Sp.pt (RingHom.id ℂ))
      (weightOne 3) (complexify 3) (integralSp 3) (integral_isometric 3)
      (openConePure ∘ coneR.an coneR_over) ∧
      ¬ ((openConePure ∘ coneR.an coneR_over) ⁻¹'
        {siegelOrbit 3 (PeriodJoint.siegel ComplexFibre.branchPoint)}).Countable) := by
  rw [same_analytic_arrows.1,same_analytic_arrows.2]
  exact ⟨⟨open_pure_lifts.1,open_pure_fibres.1⟩,open_pure_lifts.2,open_pure_fibres.2⟩

end Q478.TheoremSeven.Seven56
end
