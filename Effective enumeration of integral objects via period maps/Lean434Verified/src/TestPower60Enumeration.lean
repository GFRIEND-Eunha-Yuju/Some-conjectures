import TestPower60BranchVanish
import Q478HodgeAssembly

/-! # Effective enumeration for isolated or klt singularities (Theorem 6.1)

The program has the same input and output types as in Theorem 5.1.
No log comparison, vanishing, discrepancy or trace oracle is an argument. -/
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
open Positive.Point57 Q478.Discrepancy56 OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Geo

open Q478.Power60

theorem no_projective_obstruction : ¬ ProjectiveObstruction := by
  intro bad
  exact @no_exterior_loss HodgeComparison.assembled (exterior_of_projective bad)

/-- Every certificate enumerator already works on the enlarged domain. -/
theorem program_isolated_or_klt {g : PlaceRaw.Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) :
    EnumeratesAfterResolution.{u,v} g isolatedOrKlt := by
  by_contra fail
  exact no_projective_obstruction (failure_projective hg fail)

/-- The same partial recursive machine, with its count, certificates,
original lift, quotient and general klt guarantees. -/
theorem effective_enumeration (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,0} g (fun _ => True) ∧
      EnumeratesAfterResolution.{u,v} g isolatedOrQuotient ∧
      EnumeratesAfterResolution.{u,v} g isolatedOrKlt := by
  obtain ⟨g,hg,hc,he,hl,hq⟩ := enumeration.{u,v} h
  exact ⟨g,hg,hc,he,hl,hq,program_isolated_or_klt he⟩

/-- Theorem 6.1, with only Hypothesis 2.1 as the external assumption. -/
theorem theorem_6_1 (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesAfterResolution.{u,v} g isolatedOrKlt := by
  obtain ⟨g,hg,hc,_,_,_,he⟩ := effective_enumeration.{u,v} h
  exact ⟨g,hg,hc,he⟩

#check @effective_enumeration
#check @theorem_6_1
#print axioms HodgeComparison.assembled
#print axioms no_projective_obstruction
#print axioms program_isolated_or_klt
#print axioms effective_enumeration
#print axioms theorem_6_1
end Positive.TheoremSix.Descent56
