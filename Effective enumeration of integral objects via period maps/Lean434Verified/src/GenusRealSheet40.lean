import GenusUpper40
import GenusMixedOrder40
import GenusRealBig40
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
open Filter

/-- In all sufficiently large even degrees, *before* choosing the initial
finite quotient, there is an ordinary power with a sheet at its true tensor
weight. Both big twists are for the actual graded prolongation on this sheet. -/
theorem rounded_tail (hg : BaseEstimate h W) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ D : W.T.X.Line,
      0 < n ∧ BasePower h W n D ∧ Big (D / boundaryLine W.edge) ∧
      ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W D (r.graphTensorWeight h n), T.s = 1 ∧
          T.q.map.ker ≤ start.map.ker ∧
          (r.griffithsLogGauge h T.B → ∃ N : T.B.Z.X.Line,
            r.GradeWeightFrames h W T.B n N ∧ Eff (N / T.B.μ.hom.lineMap D) ∧ Big N ∧
            ∀ k ≤ r.graphTensorWeight h n + 1, Big (N / boundaryLine T.B.boundary.divisor ^ k)) := by
  filter_upwards [eventually_gt_atTop 0, hg.eventual_twisted h W r] with n hn hs
  intro he
  obtain ⟨D,hD,hb,ht⟩ := hs
  refine ⟨D,hn,hD,hb,fun start ↦ ?_⟩
  obtain ⟨T,h1,hq⟩ := ht (r.graphTensorWeight h n) start
  refine ⟨T,h1,hq,fun ha ↦ ?_⟩
  obtain ⟨N,hN,heff,hbig,-⟩ := r.gradeFrames_big_of_power h W hD he T ha
  exact ⟨N,hN,heff,hbig,fun _ hk ↦ T.big_div_boundary_of_eff heff hk⟩

#print axioms rounded_tail
end SelectedFrame.Restriction
end Positive.Active
end
