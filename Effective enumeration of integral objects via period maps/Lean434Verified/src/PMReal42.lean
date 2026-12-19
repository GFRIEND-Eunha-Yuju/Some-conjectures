import PMAlgebraize42
/-! # Algebraic realizations and the true terminal order on every deep sheet -/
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

section
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ

open OAI.NumberTheory.Vojta.Geometry.Numerical CartierSlice

/-- No restriction on the rank, the spectrum, or the Hodge index. -/
theorem graph_realization (k : ℤ) :
    Nonempty (Realization (r.degreeReadings h T.B n k Set.univ).toMod) := by
  obtain ⟨d,hd⟩ := exists_pure T.B.Z.π
  exact realization_of_vb hd (r.degreeReadings_vb_real h W T.B n k)

/-- A generation obstruction cannot occur on an interval of any length. -/
theorem no_interval_defect : ¬ IntervalDefect (h := h) (T := T) (n := n) := by
  rintro ⟨a,c,hac,_,hi,_⟩
  obtain ⟨y,hy⟩ := (hi a le_rfl hac).2
  obtain ⟨d,hd⟩ := exists_pure T.B.Z.π
  exact hy (span_of_vb hd (r.degreeReadings_vb_real h W T.B n (a : ℤ)) y)

theorem rounded_order_real (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) : RoundedOrder (h := h) (T := T) (n := n) :=
  (rounded_order_iff_intervals hn he hl ha).mpr no_interval_defect

theorem sheet_of_terminal (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) (hp : TerminalSlope (h := h) (T := T) (n := n)) :
    Big (canonical T.B.Z.π) ∧ r.HasSheet :=
  (rounded_order_real hn he hl ha).of_slope hp
end

/-- All graded models and all adjacent arrows now exist on the *same*
refinement that enforces the prescribed finite quotient. -/
theorem realized_deep_from_periods :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ D : W.T.X.Line,
      0 < n ∧ BasePower h W n D ∧ Big (D / boundaryLine W.edge) ∧
      ∀ l : ℕ, r.graphP₀ h n ≤ l → ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W D l, T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
        Big (T.B.twist D l) ∧ Big (T.B.twist D l / boundaryLine T.B.boundary.divisor) ∧
        (∀ k : ℤ, Nonempty (Realization (r.degreeReadings h T.B n k Set.univ).toMod)) ∧
        RoundedOrder (h := h) (T := T) (n := n) ∧
        (TerminalSlope (h := h) (T := T) (n := n) → Big (canonical T.B.Z.π) ∧ r.HasSheet) := by
  filter_upwards [r.real_deep_from_periods h W] with n hs
  intro he
  obtain ⟨D,hn,hD,hb,ht⟩ := hs he
  refine ⟨D,hn,hD,hb,fun l hl start ↦ ?_⟩
  obtain ⟨T,hT,hk,hQ,hQ',_,ho,_⟩ := ht l hl start
  have hr := ho.mpr no_interval_defect
  exact ⟨T,hT,hk,hQ,hQ',graph_realization,hr,hr.of_slope⟩

#print axioms graph_realization
#print axioms rounded_order_real
#print axioms realized_deep_from_periods
end SelectedFrame.Restriction
end Positive.Active
end
