import TestSheetDim45
import TestMovingApply45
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

/-- The input patch controls the dimension of every refinement. We may fix
any finite quotient and any lower bound for the marked power. -/
theorem positive_at_length_low (start : FiniteImage (F.C.loopGroup r.b)) (cutoff : ℕ)
    (dim : topologicalKrullDim P.O.X ≤ 2) :
    ∃ (n : ℕ) (D : W.T.X.Line), cutoff ≤ n ∧ 0 < n ∧ Even n ∧ BasePower h W n D ∧
      Big (D / boundaryLine W.edge) ∧ ∃ T : r.Twisted W D (r.graphP₀ h n),
        T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
        ∃ a U S, AtOrder (h := h) (T := T) (n := n) a U S ∧
          Big (T.B.twist D (r.graphP₀ h n) ^ a / U) ∧ Big (canonical T.B.Z.π) := by
  obtain ⟨n,D,hc,hn,he,hd,hb,T,hs,hk,a,U,S,ho⟩ := r.endpoint_at_length h W start cutoff
  have hm := ho.residual_low (T.sheet_dim.le.trans dim)
  exact ⟨n,D,hc,hn,he,hd,hb,T,hs,hk,a,U,S,ho,hm,(ho.geometry.2.2 hm).1⟩

theorem positive_endpoint_low (start : FiniteImage (F.C.loopGroup r.b))
    (dim : topologicalKrullDim P.O.X ≤ 2) : r.PositiveEndpoint h W := by
  obtain ⟨n,D,_,_,_,_,_,T,_,_,a,U,S,ho,hb,_⟩ := r.positive_at_length_low h W start 0 dim
  exact ⟨n,D,T,a,U,S,ho,hb⟩

#print axioms positive_at_length_low
#print axioms positive_endpoint_low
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

section
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K : IntermediateField ℚ ℂ} {b : Sp K ⟶ S}
  {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ} (P : PlaceSheet ρ L z α l)
local notation "F₀" => P.N.frameOn P.ec P.C P.Q P.hQ L.cover
local notation "c₀" => PureFrameTate.selected_compatible L.charts F₀

theorem place_positive_low (dim : topologicalKrullDim P.Q.O.X ≤ 2) : PlacePositive P :=
  P.X.r.positive_endpoint_low c₀ P.X.W P.X.T.q dim

theorem target_of_low_patch (dim : topologicalKrullDim P.Q.O.X ≤ 2) : QuotientTarget P.X.r :=
  quotient_of_place_positive P (place_positive_low P dim)

#print axioms place_positive_low
#print axioms target_of_low_patch
end
end Positive.Whole.ConnectedCurve
end
