import TestVanish57Program
import TestPower60BranchLoss

/-! # From a failure on an arithmetic input to a projective stratum

The same program still has both of its unconditional earlier guarantees.
The implication below is not a vanishing theorem. -/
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

def ProjectiveObstruction : Prop :=
  ∃ (X : ComplexVariety) (_ : IsAffine X.scheme) (hX : X.IsNormal)
    (Y : BirationalModel X) (x : X.scheme), LogLossAt hX Y x ∧
      ∃ (W : BirationalModel X) (p : W.variety.scheme ⟶ Y.variety.scheme),
        IsProjective p ∧ Surjective p ∧ Birat p ∧ W.morphism = p ≫ Y.morphism ∧
          BranchLoss W x

theorem LogLoss.projective (h : LogLoss) : ProjectiveObstruction := by
  obtain ⟨X,aff,hX,Y,x,bad⟩ := h
  obtain ⟨W,p,pr,su,bi,eq,loss⟩ := ample_loss hX Y x bad
  exact ⟨X,aff,hX,Y,x,bad,W,p,pr,su,bi,eq,loss.stratum⟩

theorem failure_projective {g : PlaceRaw.Input →. Reply} (hg : EnumeratesWithCertificates.{u,v} g)
    (fail : ¬ EnumeratesAfterResolution.{u,v} g isolatedOrKlt) : ProjectiveObstruction :=
  ((failure_iff_chartLogFailure hg).mp fail).logLoss.projective

theorem enumeration_or_projective (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,0} g (fun _ => True) ∧
      EnumeratesAfterResolution.{u,v} g isolatedOrQuotient ∧
      (EnumeratesAfterResolution.{u,v} g isolatedOrKlt ∨ ProjectiveObstruction) := by
  obtain ⟨g,hg,hc,he,hl,hq,cases⟩ := enumeration_or_logLoss.{u,v} h
  exact ⟨g,hg,hc,he,hl,hq,cases.imp_right LogLoss.projective⟩

#print axioms LogLoss.projective
#print axioms failure_projective
#print axioms enumeration_or_projective
#check enumeration_or_projective
end Positive.TheoremSix.Descent56
