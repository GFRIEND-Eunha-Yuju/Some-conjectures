import TestSeven54Examples

/-! # The very same maps on the original normalization and contraction
Record the concrete periods separately since the constructor of `SevenPeriod`
quantifies over its target and its resolution. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Twelve.LegendreProduct
open PolarizedOrbit (integralSp)
open Positive Positive.TheoremSix Positive.Active Positive.Active.RelativeDiagonal
open Positive.PathGeneration Positive.Whole.Seven44 Seven53
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 6500

def surfacePure : surfaceJ.obj.ratPt → Set (PureDomain 2) := siegelOrbit 2 ∘ surfaceMap
def conePure : coneJ.obj.ratPt → Set (PureDomain 3) := siegelOrbit 3 ∘ coneMap

theorem atlas_pure :
    ((∀ c, (surfacePure ⁻¹' {c}).Finite) ∧
      (∀ u, surfacePure (surfaceJ.source u) = surfacePure (surfaceJ.target u))) ∧
    ((∀ c, (conePure ⁻¹' {c}).Finite) ∧
      (∀ u, conePure (coneJ.source u) = conePure (coneJ.target u))) :=
  ⟨⟨fibres finite_and_invariant.1.1, fun u ↦ congrArg (siegelOrbit 2) (finite_and_invariant.1.2 u)⟩,
    fibres finite_and_invariant.2.1, fun u ↦ congrArg (siegelOrbit 3) (finite_and_invariant.2.2 u)⟩

/-- Here the smooth sources are exactly those of the original examples,
not the models obtained by further resolving a Chow modification. -/
theorem original_pure_lifts :
    Pure.AfterResolution (ρ := pY ℂ) (s := Sp.pt (RingHom.id ℂ))
      (weightOne 2) (complexify 2) (integralSp 2) (integral_isometric 2)
      (surfacePure ∘ surfaceDown) ∧
    Pure.AfterResolution (ρ := Glue.blowdown ≫ πX) (s := Sp.pt (RingHom.id ℂ))
      (weightOne 3) (complexify 3) (integralSp 3) (integral_isometric 3)
      (conePure ∘ coneDown) := by
  have := Fibre.complex_resolution.smoothSource
  have : Smooth (pY ℂ) := SmoothOfRelativeDimension.smooth 2 _
  have : Smooth (Glue.blowdown ≫ πX) := (Glue.smooth_glued smoothN_πY).smooth
  exact ⟨after_resolution (ρ := pY ℂ) (s := Sp.pt (RingHom.id ℂ)) atlas_resolved_siegel.1,
    after_resolution (ρ := Glue.blowdown ≫ πX) (s := Sp.pt (RingHom.id ℂ)) atlas_resolved_siegel.2.1⟩

/-- The surface composite retains finite fibres. Even countability fails
for the indicated fibre of the threefold composite. -/
theorem original_pure_fibres :
    (∀ c, ((surfacePure ∘ surfaceDown) ⁻¹' {c}).Finite) ∧
    ¬ ((conePure ∘ coneDown) ⁻¹'
      {siegelOrbit 3 (PeriodJoint.siegel ComplexFibre.branchPoint)}).Countable := by
  refine ⟨fibres atlas_resolved_siegel.2.2.1, fun h ↦ atlas_resolved_siegel.2.2.2 (h.mono ?_)⟩
  exact fun _ he ↦ congrArg (siegelOrbit 3) he

/-- The presentations in `PresentedInfinite` are `identityAtlas` of exactly
these projections. `surfaceJ` and `coneJ` are their respective complex fibres. -/
theorem both_presentations :
    (PresentedInfinite surfaceProjection genericPoint ∧ SevenPeriod surfaceJ ∧
      topologicalKrullDim (R₀ surfaceAtlas complexPoint).U = 2) ∧
    (PresentedInfinite coneProjection genericPoint ∧ SevenPeriod coneJ ∧
      topologicalKrullDim (R₀ coneAtlas complexPoint).U = 3 ∧
      nnNormal (R₀ coneAtlas complexPoint).U) :=
  ⟨⟨both_presented.1, surface_seven_period, atlas_dimensions.1⟩,
    both_presented.2, cone_seven_period, atlas_dimensions.2⟩

end Q478.TheoremSeven.Seven54
end
