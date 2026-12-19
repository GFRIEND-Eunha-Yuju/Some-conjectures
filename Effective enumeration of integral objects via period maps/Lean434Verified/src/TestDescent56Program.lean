import TestDescent56

/-! A uniform consumer of §6.1 descent. The resolution, period, and group are
kept through the construction of the charts. The quotient-chart corollary
is a special case, not a characterization of klt. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.External Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.Seven44 Positive.Whole.ConnectedCurve Positive.PathGeneration
open scoped Classical TensorProduct ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 850000
universe u v
namespace Positive.TheoremSix.Descent56
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut Isolated.Normal50

/-- The promise is geometric. Neither a group action nor resolution data
are added to the input of the partial recursive program. -/
def isolatedOrQuotient {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop :=
  isolatedLocus J ∨ (nnNormal J.reduced.obj.X ∧ InvariantCharts J)

/-- The same machine, same base embedding, and same certificate predicate
for the two alternatives. The isolated case does not assume normality. -/
theorem program {g : PlaceRaw.Input →. Reply} (hg : EnumeratesWithCertificates.{u,v} g) :
    EnumeratesAfterResolution.{u,v} g isolatedOrQuotient := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,hp,hcase⟩ := lift
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  apply hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
  rcases hcase with dim | ⟨hn,hc⟩
  · exact isolated_chart_condition T h.generic ρ dim hp
  · have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U :=
      ChartFiniteType.fiber_affine T _
    obtain ⟨L⟩ := real_of_invariants hn hc hp
    exact condition_of_local_lift ρ L

theorem enumeration (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,0} g (fun _ => True) ∧
      EnumeratesAfterResolution.{u,v} g isolatedOrQuotient := by
  obtain ⟨g,hg,hc,he,hl,_⟩ := enumeration_from_hypothesis.{u,v,0} h
  exact ⟨g,hg,hc,he,hl,program he⟩

#print axioms program
#print axioms enumeration
end Positive.TheoremSix.Descent56
