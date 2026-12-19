import TestMoving
import TestTerminalApply
import PMRoute42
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
section Saturated
open Deng.SatSingular GramTransition GramImage OpenRank
open ImmersedPolarized Q478.Twelve.PolarizedDifferential Deng.FilteredReadings.Coframe
open Deng.SatSingular.GramBound
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
local notation "H₀" => r.readingHiggs h T.B n
set_option quotPrecheck false in
local notation "𝒜" => fun j : Fin (m+2) ↦ (ℛ j.val).toMod
set_option quotPrecheck false in
local notation "δ" => fun j : Fin (m+1) ↦ ((adjacent_log_actions (r := r) (h := h)
    (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue
open Deng.SatSingular.GraphKernel
local notation "φ" => T.B.Z.π.anHolMap cxPt

open TopologicalSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2600000
local notation "K₀" => graphKilled (h := h) (T := T) (n := n)
variable {a : ℕ} {U S : T.B.Z.X.Line}
open Analytic.Form Deng.SmoothMetric OAI.NumberTheory.Vojta.Geometry.Numerical

/-- Both tests hold on the very same line coming from the terminal order. -/
theorem AtOrder.moving_and_trace (ho : AtOrder (h := h) (T := T) (n := n) a U S) :
    NonpositiveOnMoving T.B.Z.X S ∧
    ∀ (τ : KForm T.B.Z.ratPt) (x : T.B.Z.ratPt) (ξ : Form T.B.Z.ratPt),
      (frames (T.B.Z.holLine cxPt S⁻¹)).HasMetric ξ → 0 ≤ traceDegree τ x ξ := by
  obtain ⟨d,bad,ψ,hdata⟩ := ho.graph_data
  exact hdata.moving_and_trace T.B.active_snc.isClosed (exists_off_snc T.B.active_snc)
    (fun x _ ↦ graph_kernel_test (h := h) (T := T) (n := n) d a x)
end Saturated

open Analytic.Form Deng.SmoothMetric Deng.SatSingular OAI.NumberTheory.Vojta.Geometry.Numerical
/-- A purely geometric obstruction. There is no arithmetic input, Hodge
structure or auxiliary choice of a cover in this proposition. -/
def MovingSeparation : Prop :=
  ∃ (Z : SchFT ℂ) (_ : Smooth Z.π) (_ : IsProjective Z.π) (_ : IsIntegral Z.X)
    (S : Z.X.Line) (Φ : NOne Z.X →ₗ[ℝ] ℝ),
    NonpositiveOnMoving Z.X S ∧
    (∀ (τ : KForm Z.ratPt) (x : Z.ratPt) (ξ : Form Z.ratPt),
      (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ → 0 ≤ traceDegree τ x ξ) ∧
    (∀ z ∈ pseudoeffective Z.X, 0 ≤ Φ z) ∧ 0 < Φ (numClass S) ∧
    numClass S⁻¹ ∉ pseudoeffective Z.X

theorem SeparatedEndpoints.moving {r : F.Restriction} {h : PureFrameGrading.Compatible b G F.A F.q}
    {W : WindowCompletion P.O} {start : FiniteImage (F.C.loopGroup r.b)}
    (hs : r.SeparatedEndpoints h W start) : MovingSeparation := by
  obtain ⟨n,D,_,_,_,_,_,T,_,_,a,U,S,ho,ha,_,Φ,_,hp,_,hu,hu',_⟩ := hs 0
  have hpos : 0 < Φ (numClass S) := lt_of_lt_of_le (Nat.cast_pos.mpr ha) (hu.trans hu')
  obtain ⟨hm,ht⟩ := ho.moving_and_trace
  refine ⟨T.B.Z,T.B.smooth,T.B.proj,T.B.integral,S,Φ,hm,ht,hp,hpos,?_⟩
  intro hmem
  have hneg := hp _ hmem
  rw [← one_div S,numClass_div T.B.Z.π,numClass_one T.B.Z.π,map_sub,map_zero] at hneg
  exact hpos.not_ge (sub_nonneg.mp hneg)
#print axioms AtOrder.moving_and_trace
#print axioms SeparatedEndpoints.moving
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

theorem ArithmeticSeparation.moving (hs : ArithmeticSeparation.{i}) : MovingSeparation := by
  obtain ⟨K,hK,rows,S,h,D,g,U,A,B,hU,hA,hB,hUA,d,w,k,T,ρ,⟨L⟩,hp⟩ := hs
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  obtain ⟨Z,z,α,e,hc,hr,ht,C,_,_,_,hall⟩ := hp
  obtain ⟨⟨P⟩,hP⟩ := (hall ρ).2.2 L 0
  exact SeparatedEndpoints.moving (hP P).2.2

/-- Any failure of lifted enumeration entails failure of the geometric
movable-curve implication on a smooth complex projective variety. -/
theorem enumeration_or_moving_separation :
    (∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,i} g (fun _ => True)) ∨
    MovingSeparation :=
  (enumeration_or_separation.{u,v,i}).imp_right ArithmeticSeparation.moving
#print axioms ArithmeticSeparation.moving
#print axioms enumeration_or_moving_separation
end Positive.Whole.ConnectedCurve
end
