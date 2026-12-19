import TestMovingLow45
import TestPicOne44
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open Filter Topology Function
set_option maxRecDepth 6144
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 450000
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize

open Analytic.Form Deng.SmoothMetric Deng.SatSingular OAI.NumberTheory.Vojta.Geometry.Numerical
section
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
  {a : ℕ} {U S : T.B.Z.X.Line}

/-- A separator for the actual residual would be negative on the inverse
of the saturated determinant, including all of the saturation defect. -/
theorem AtOrder.residual_of_dual (ho : AtOrder (h := h) (T := T) (n := n) a U S)
    (hS : numClass S⁻¹ ∈ pseudoeffective T.B.Z.X) : Big (T.B.twist D l ^ a / U) := by
  obtain ⟨ha,hef,_⟩ := ho.geometry
  by_contra hn
  obtain ⟨Φ,_,hp,_,hu,hs⟩ := residual_separator (Z := T.B.Z) T.two_big.1 hn
  have hpos : 0 < Φ (numClass S) := lt_of_lt_of_le (Nat.cast_pos.mpr ha) (hu.trans (hs S hef).1)
  have hneg := hp _ hS
  rw [← one_div S, numClass_div T.B.Z.π, numClass_one T.B.Z.π, map_sub, map_zero] at hneg
  exact hpos.not_ge (sub_nonneg.mp hneg)

/-- No additional edge, metric-extension or slope hypothesis is needed. -/
theorem AtOrder.residual_low (ho : AtOrder (h := h) (T := T) (n := n) a U S)
    (dim : topologicalKrullDim T.B.Z.X ≤ 2) : Big (T.B.twist D l ^ a / U) :=
  ho.residual_of_dual (ho.moving_and_trace.1.dual_pseudoeffective_low T.B.Z.π dim)

theorem AtOrder.sheet_low (ho : AtOrder (h := h) (T := T) (n := n) a U S)
    (dim : topologicalKrullDim T.B.Z.X ≤ 2) : Big (canonical T.B.Z.π) ∧ r.HasSheet :=
  ho.geometry.2.2 (ho.residual_low dim)

theorem AtOrder.residual_picard_one (ho : AtOrder (h := h) (T := T) (n := n) a U S)
    (hρ : finrank ℝ (NOne T.B.Z.X) ≤ 1) : Big (T.B.twist D l ^ a / U) :=
  ho.residual_of_dual (ho.moving_and_trace.1.dual_pseudoeffective_of_finrank_le_one T.B.Z.π hρ)
end

/-- Both restrictions apply to a *single* model, with all original tests. -/
def HigherMovingSeparation : Prop :=
  ∃ (Z : SchFT ℂ) (_ : Smooth Z.π) (_ : IsProjective Z.π) (_ : IsIntegral Z.X)
    (S : Z.X.Line) (Φ : NOne Z.X →ₗ[ℝ] ℝ),
    3 ≤ topologicalKrullDim Z.X ∧ 2 ≤ finrank ℝ (NOne Z.X) ∧ NonpositiveOnMoving Z.X S ∧
    (∀ (τ : KForm Z.ratPt) (x : Z.ratPt) (ξ : Form Z.ratPt),
      (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ → 0 ≤ traceDegree τ x ξ) ∧
    (∀ z ∈ pseudoeffective Z.X, 0 ≤ Φ z) ∧ 0 < Φ (numClass S) ∧
    numClass S⁻¹ ∉ pseudoeffective Z.X

theorem MovingSeparation.higher (hs : MovingSeparation) : HigherMovingSeparation := by
  obtain ⟨Z, hsm, hp, hi, S, Φ, hρ, hm, ht, hΦ, hpos, hn⟩ := hs.ge_two
  exact ⟨Z,hsm,hp,hi,S,Φ,hm.three_le_of_not_pseudoeffective Z.π hn,hρ,hm,ht,hΦ,hpos,hn⟩

theorem SeparatedEndpoints.higher {r : F.Restriction} {h : PureFrameGrading.Compatible b G F.A F.q}
    {W : WindowCompletion P.O} {start : FiniteImage (F.C.loopGroup r.b)}
    (hs : r.SeparatedEndpoints h W start) : HigherMovingSeparation := hs.moving.higher

#print axioms AtOrder.residual_low
#print axioms AtOrder.sheet_low
#print axioms AtOrder.residual_picard_one
#print axioms SeparatedEndpoints.higher
end SelectedFrame.Restriction
end Positive.Active
end
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.EffectiveVojta Q478.External Q478.Cover Q478.Cover.BoundaryInertia
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open scoped Classical ENat TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v i
namespace Positive.Whole.ConnectedCurve
open OrderComparison TransverseOrders PathGeneration.LocalSystem BoundaryDetection Resolved
open LogPullback CurvePeriod
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction finiteReal WindowCompletion.sm WindowCompletion.proj
  WindowCompletion.inc WindowCompletion.integral SheetModel.integral SheetModel.proj SheetModel.smooth
  FinitePatch.irr FinitePatch.sm RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
open Q478.Twelve.PeriodFrames Q478.Hodge SelectedFrame.Restriction
attribute [local instance] RealLocalLift.modV RealLocalLift.finV RealLocalLift.count
  SelectedFrame.Restriction.top discreteGL discreteGL_spec FinitePatch.ne FinitePatch.inc


theorem enumeration_or_higher_moving_separation :
    (∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,i} g (fun _ => True)) ∨
    HigherMovingSeparation :=
  (enumeration_or_moving_separation.{u,v,i}).imp_right MovingSeparation.higher

#print axioms enumeration_or_higher_moving_separation
end Positive.Whole.ConnectedCurve
end
