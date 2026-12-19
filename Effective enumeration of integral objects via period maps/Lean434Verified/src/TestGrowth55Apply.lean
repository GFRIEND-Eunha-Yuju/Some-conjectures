import TestGrowth55Iterate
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

/-- The saturated determinant controls the residual on this very sheet.
Only the effective defect is multiplied in, not divided out. -/
theorem AtOrder.residual_all (ho : AtOrder (h := h) (T := T) (n := n) a U S) :
    Big (T.B.twist D l ^ a / U) := by
  rcases le_or_gt (Volume.dim T.B.Z.X) 2 with hdim | hdim
  · apply ho.residual_low
    rw [← Volume.coe_dim T.B.Z.π]
    exact_mod_cast hdim
  obtain ⟨d,hd⟩ : ∃ d : ℕ, Volume.dim T.B.Z.X = d+2 := ⟨_,(Nat.sub_add_cancel hdim.le).symm⟩
  obtain ⟨ha,hef,_⟩ := ho.geometry
  have hbig := Growth55.big_div_of_moving T.B.Z.π hd ho.moving_and_trace.1 (T.two_big.1.pow ha)
  simpa only [div_mul_div_cancel] using hbig.mul_eff hef

theorem AtOrder.sheet_all (ho : AtOrder (h := h) (T := T) (n := n) a U S) :
    Big (canonical T.B.Z.π) ∧ r.HasSheet := ho.geometry.2.2 ho.residual_all
end

/-- The construction works after every prescribed finite refinement and cutoff. -/
theorem positive_at_every_length (start : FiniteImage (F.C.loopGroup r.b)) (cutoff : ℕ) :
    ∃ (n : ℕ) (D : W.T.X.Line), cutoff ≤ n ∧ 0 < n ∧ Even n ∧ BasePower h W n D ∧
      Big (D / boundaryLine W.edge) ∧ ∃ T : r.Twisted W D (r.graphP₀ h n),
        T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
        ∃ a U S, AtOrder (h := h) (T := T) (n := n) a U S ∧
          Big (T.B.twist D (r.graphP₀ h n) ^ a / U) ∧ Big (canonical T.B.Z.π) := by
  obtain ⟨n,D,hc,hn,he,hd,hb,T,hs,hk,a,U,S,ho⟩ := r.endpoint_at_length h W start cutoff
  exact ⟨n,D,hc,hn,he,hd,hb,T,hs,hk,a,U,S,ho,ho.residual_all,ho.sheet_all.1⟩

theorem positive_endpoint (start : FiniteImage (F.C.loopGroup r.b)) : r.PositiveEndpoint h W := by
  obtain ⟨n,D,_,_,_,_,_,T,_,_,a,U,S,ho,hb,_⟩ := r.positive_at_every_length h W start 0
  exact ⟨n,D,T,a,U,S,ho,hb⟩

#print axioms AtOrder.residual_all
#print axioms AtOrder.sheet_all
#print axioms positive_at_every_length
#print axioms positive_endpoint
end SelectedFrame.Restriction
end Positive.Active
end
