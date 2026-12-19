import TestSeven54Atlas

/-! # §7: pure periods on both original complexified presentations
The normalization and the cone contraction need not have the same kind of
exceptional fibres. In both cases finiteness is proved on the atlas itself. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Positive.PathGeneration Positive.Whole.Seven44 Seven53
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 6500

/-- The Siegel map from the two-dimensional example gives a pure period
on the complex atlas of the arithmetic surface. -/
theorem surface_seven_period : SevenPeriod surfaceJ := by
  let h := Fibre.complex_resolution
  have := h.integralSource
  have := h.integralTarget
  have := h.proper
  have := h.surjective
  have := h.iso
  have := h.smoothSource
  have : Smooth (pY ℂ) := SmoothOfRelativeDimension.smooth 2 _
  exact seven_of_proper (J := surfaceJ) (f := pX ℂ) (ρ := pY ℂ) (F := surfaceMap)
    surfaceIso surface_over.1 (π ℂ) h.over (isoOpen ℂ) h.denseSource
    finite_and_invariant.1.1 finite_and_invariant.1.2 atlas_resolved_siegel.1

/-- The proper contraction suffices; `seven_of_proper` constructs the required
projective model without assuming that this contraction is projective. -/
theorem cone_seven_period : SevenPeriod coneJ := by
  have := Singularity.fibre_integral
  have := Glue.proper_blowdown
  have := Glue.surjective_blowdown
  have := Glue.isIso_away
  have : Smooth (Glue.blowdown ≫ πX) := (Glue.smooth_glued smoothN_πY).smooth
  have := Singularity.integral_of_smooth_birational Glue.blowdown Glue.birational_blowdown
  exact seven_of_proper (J := coneJ) (f := πX) (ρ := Glue.blowdown ≫ πX) (F := coneMap)
    coneIso cone_over.1 Glue.blowdown rfl Glue.away Glue.dense_preimage_away
    finite_and_invariant.2.1 finite_and_invariant.2.2 atlas_resolved_siegel.2.1

theorem both_seven_period : SevenPeriod surfaceJ ∧ SevenPeriod coneJ :=
  ⟨surface_seven_period, cone_seven_period⟩

end Q478.TheoremSeven.Seven54
end
