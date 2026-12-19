import TestSeven55Maps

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
open Q478.Cone.QuotientModel.Resolution.ComplexCharts Seven54

/-! # Unconditional period instances on the same arithmetic input -/

theorem surface_period : SevenPeriod surfaceOpenJ := by
  let h := Fibre.complex_resolution
  have := h.integralSource
  have := h.integralTarget
  have := h.proper
  have := h.surjective
  have := h.iso
  have := h.smoothSource
  have : Smooth (pY ℂ) := SmoothOfRelativeDimension.smooth 2 _
  refine seven_of_proper (J := surfaceOpenJ) (f := pX ℂ) (ρ := pY ℂ) (F := newSurfaceMap)
    surfaceChart surface_chart_over (π ℂ) h.over (isoOpen ℂ) h.denseSource
    finite_invariant.1.1 finite_invariant.1.2 ?_
  exact same_composites.1.symm ▸ atlas_resolved_siegel.1

theorem cone_period : SevenPeriod coneOpenJ := by
  have := Singularity.fibre_integral
  have := Glue.proper_blowdown
  have := Glue.surjective_blowdown
  have := Glue.isIso_away
  have : Smooth (Glue.blowdown ≫ πX) := (Glue.smooth_glued smoothN_πY).smooth
  have := Singularity.integral_of_smooth_birational Glue.blowdown Glue.birational_blowdown
  refine seven_of_proper (J := coneOpenJ) (f := πX) (ρ := Glue.blowdown ≫ πX) (F := newConeMap)
    coneChart cone_chart_over Glue.blowdown rfl Glue.away Glue.dense_preimage_away
    finite_invariant.2.1 finite_invariant.2.2 ?_
  exact same_composites.2.symm ▸ atlas_resolved_siegel.2.1

/-- Both sides use the constructor's real `J₀`, based at the very same
`presentation.generic` that occurs in the stack restriction. -/
theorem arithmetic_witnesses :
    (PresentedInfinite surfaceP presentation.generic ∧ SevenPeriod surfaceOpenJ ∧
      topologicalKrullDim (R₀ surfaceD atComplex).U = 2) ∧
    (PresentedInfinite coneP presentation.generic ∧ SevenPeriod coneOpenJ ∧
      topologicalKrullDim (R₀ coneD atComplex).U = 3 ∧ nnNormal (R₀ coneD atComplex).U) :=
  ⟨⟨open_presentations.1, surface_period, open_dimensions.1⟩,
    open_presentations.2, cone_period, open_dimensions.2⟩

end Q478.TheoremSeven.Seven55
end
