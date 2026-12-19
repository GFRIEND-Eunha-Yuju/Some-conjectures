import TestHigher52Resolve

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
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 90000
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
open Deng.SatSingular.GramBound
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
section MatchedData
set_option backward.isDefEq.respectTransparency true
variable {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hl : (Chain.ofGrading C).p₀ ≤ l)
    (hv : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C) i hi
local notation "θ₁" => Chain.θ (Chain.ofGrading C) k₁
local notation "R₁" => T.lastRank C i hi hl hv
local notation "D₁" => T.lastSatDet C i hi hl hv
local notation "e₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) (T.lastInclusion C i hi hl hv)
local notation "S₁" => saturation (e₁)
local notation "j₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) (ModSh.Sub.subtype (T.lastSaturation C i hi hl hv))
local notation "hN" => SatKernel.graded_piece_vb_all C hv k₁
set_option quotPrecheck false in
local notation "hE" => (T.lastSaturation_fp C i hi hl hv).ft
local notation "hr₁" => T.lastSaturation_rank C i hi hl hv

open Deng.SatSingular.ResolveRank44
open Deng.Higher52
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
/-- Specialize with the *original* last determinant, not an arbitrary line. -/
theorem graphLast_resolved_image :
    ResolvedImage T.B.Z.π (hN) (hE) (hr₁) (j₁) (θ₁) (T.lastDet C i hi hl hv) := by
  have he := T.lastSatDet_div_lastDet C i hi hl hv
  unfold Twisted.lastSatDet at he
  exact resolve_image (U := T.lastDet C i hi hl hv) T.B.Z.π (hN) (hE) (hr₁) (j₁) (θ₁)
    (T.lastRank_pos C i hi hl hv) he
    (graphLast_normalized (T := T) C i hi hl hv)

#print axioms graphLast_resolved_image
end MatchedData
end Saturated
end SelectedFrame.Restriction
end Positive.Active
end
