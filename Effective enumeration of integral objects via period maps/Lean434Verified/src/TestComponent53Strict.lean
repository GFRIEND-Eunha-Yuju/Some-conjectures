import TestComponent53Program

/-! # Strict obstructions at every order cutoff, on the selected cover -/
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

/-- No change of line bundle or order when passing to the strict image.
Every lower cutoff and every starting quotient are allowed. -/
def StrictFailure (start : FiniteImage (F.C.loopGroup r.b)) : Prop :=
  ∀ cutoff : ℕ, ∃ (n : ℕ) (D : W.T.X.Line), cutoff ≤ n ∧ 0 < n ∧ Even n ∧
    BasePower h W n D ∧ Big (D / boundaryLine W.edge) ∧
    ∃ T : r.Twisted W D (r.graphP₀ h n), T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
      ∃ a U S, AtOrder (h := h) (T := T) (n := n) a U S ∧
        WithStrictImage (h := h) (T := T) (n := n) a U S ∧ 0 < a ∧ Eff (S / U) ∧
        3 ≤ topologicalKrullDim T.B.Z.X ∧ 2 ≤ finrank ℝ (NOne T.B.Z.X) ∧
        NonpositiveOnMoving T.B.Z.X S ∧ numClass S⁻¹ ∉ pseudoeffective T.B.Z.X ∧
        let Q := T.B.twist D (r.graphP₀ h n)
        ∃ Φ : NOne T.B.Z.X →ₗ[ℝ] ℝ, Φ (numClass Q) = 1 ∧
          (∀ z ∈ pseudoeffective T.B.Z.X, 0 ≤ Φ z) ∧
          (∀ M : T.B.Z.X.Line, Approximable M → 0 ≤ Φ (numClass M)) ∧
          (a : ℝ) ≤ Φ (numClass U) ∧ Φ (numClass U) ≤ Φ (numClass S) ∧
          ∀ b d : ℕ, b < a * d → Φ (numClass (Q ^ b / S ^ d)) ≤ -1

theorem SeparatedEndpoints.strict {r : F.Restriction} {h : PureFrameGrading.Compatible b G F.A F.q}
    {W : WindowCompletion P.O} {start : FiniteImage (F.C.loopGroup r.b)}
    (hs : r.SeparatedEndpoints h W start) : r.StrictFailure h W start := by
  intro cutoff
  obtain ⟨n,D,hc,hn,he,hd,hb,T,hs,hk,a,U,S,ho,ha,hef,Φ,hΦ,hp,hA,hu,hu',hm⟩ := hs cutoff
  have hpos : 0 < Φ (numClass S) := lt_of_lt_of_le (Nat.cast_pos.mpr ha) (hu.trans hu')
  have hne : numClass S⁻¹ ∉ pseudoeffective T.B.Z.X := by
    intro hmem
    have hneg := hp _ hmem
    rw [← one_div S,numClass_div T.B.Z.π,numClass_one T.B.Z.π,map_sub,map_zero] at hneg
    exact hpos.not_ge (sub_nonneg.mp hneg)
  have mov := ho.moving_and_trace.1
  exact ⟨n,D,hc,hn,he,hd,hb,T,hs,hk,a,U,S,ho,ho.strict_image,ha,hef,
    mov.three_le_of_not_pseudoeffective T.B.Z.π hne,
    mov.two_le_finrank_of_not_pseudoeffective T.B.Z.π hne,mov,hne,Φ,hΦ,hp,hA,hu,hu',hm⟩

#print axioms SeparatedEndpoints.strict
end SelectedFrame.Restriction
end Positive.Active
end
