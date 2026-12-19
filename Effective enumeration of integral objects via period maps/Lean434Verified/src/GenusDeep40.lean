import GenusBaseEstimate40
import GenusRealBridge40

/-! # Big powers and deep covers from the period data alone -/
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

/-- On every completion the Griffiths estimate holds without choosing a
restriction, finite group or extension as an extra hypothesis. -/
theorem estimate_from_periods : BaseEstimate h W := by
  obtain ⟨q⟩ := F.has_restriction
  exact q.baseEstimate_arbitrary h W

/-- The ordinary Griffiths prolongations are eventually big after subtracting
any fixed line. Neither a common denominator nor a smooth prolongation is
required. The statement concerns every algebraic representative. -/
theorem base_powers_from_periods (Q : W.T.X.Line) :
    BaseBig h W ∧ ∀ᶠ n : ℕ in atTop, (∃ A, BasePower h W n A) ∧
      ∀ A : W.T.X.Line, BasePower h W n A → Big (A / Q) := by
  have hg := estimate_from_periods h W
  obtain ⟨N,hN,_⟩ := baseFamily h W hg
  exact ⟨hg.baseBig h W, (hg.eventually_big h W Q).mono fun n hn ↦ ⟨⟨N n,hN n⟩,hn⟩⟩

/-- Any prescribed depth function can be used on the *actual* cover, even
when it grows with the tensor exponent. No analytic or numerical tests on
the boundary are required for these two bigness assertions. -/
theorem deep_from_periods (weight : ℕ → ℕ) (start : FiniteImage (F.C.loopGroup r.b)) :
    ∀ᶠ n : ℕ in atTop, ∃ (A : W.T.X.Line) (T : r.Twisted W A (weight n)),
      BasePower h W n A ∧ T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
      Big (T.B.twist A (weight n)) ∧ Big (T.B.twist A (weight n) / boundaryLine T.B.boundary.divisor) ∧
      ∃ X : F.SectionModel (weight n), X.W = W ∧ HEq X.D A ∧ HEq X.T T :=
  (estimate_from_periods h W).model_for_tensor h W r weight start

/-- Choose the actual tensor size before the starting quotient. In the
last implication the three remaining geometric tests are exposed on
this same sheet, rather than promised for some unrelated cover. -/
theorem sheet_from_periods (cutoff : ℕ) :
    ∃ (n : ℕ) (D : W.T.X.Line), cutoff ≤ n ∧ 0 < n ∧ Even n ∧ BasePower h W n D ∧
      Big (D / boundaryLine W.edge) ∧ ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W D (r.graphTensorWeight h n), T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
          ((r.griffithsLogGauge h T.B ∨ ∃ N, r.MarkedTop h W T.B n N) →
          MixedBlocks (h := h) (T := T) (n := n) →
          RoundedOrder (h := h) (T := T) (n := n) ∧
          (TerminalSlope (h := h) (T := T) (n := n) → Big (canonical T.B.Z.π) ∧ r.HasSheet)) :=
  r.real_sheet_at_least h W (estimate_from_periods h W) cutoff

#print axioms estimate_from_periods
#print axioms base_powers_from_periods
#print axioms deep_from_periods
#print axioms sheet_from_periods
end SelectedFrame.Restriction
end Positive.Active
end
