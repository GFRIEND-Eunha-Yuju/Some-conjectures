import GenusDense40
import GenusMixedOrder40
import GenusBalanced40

/-! # The mixed scalar test on the chosen sheet of the deep reduction

Only the open pulled-back line is tested. There is no selected-boundary
marking or extension as input. The scalar and block tests use the same
set of points. -/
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
open Filter Topology
section Sheet
variable {Y : SchFT ℂ} {π : Y ⟶ P.O} {m : ℕ}
    (B : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "Δ" => B.boundary.divisor
local notation "E₁" => B.μ.hom ⁻¹' W.edge
local notation "ι₁" => forgetOff (Y := B.Z) (E := E₁) B.boundary.subset
local notation "v₁" => r.resolvedWeight h W B
local notation "β₀" => HolSheaf.map B.baseOpen B.baseHol
local notation "ι₀" => HolSheaf.map B.sheetInv B.sheetInvHol

/-- The test is intrinsic to the full open line and the chosen degree, before
constructing a marking on the selected complement. -/
def TrialAt (n : ℕ) (x : B.Z.ratPt) : Prop :=
  ∀ a : Equation Δ x, ∃ t : (HolSheaf (Off (E₁))).Rawˣ,
    (∀ᶠ q in punct (E₁) x,
      ((ι₀).lineMap ((β₀).lineMap ((baseCocycle h W).line ^ n))).RegAt q t) ∧
    AtRadius a (MetricCocycle.length ((baseWeight h W ^ n) ∘ restrictMap B.μ W.edge) t)

/-- An arbitrary trial germ at each mixed point suffices. The compact line
is the actual numerator of both big twists, not an unspecified extension. -/
theorem gradeFrames_of_trial {n : ℕ} {D : W.T.X.Line} (ha : BalancedPower h W n D)
    (he : Even n) (hm : ∀ x : B.Z.ratPt,
      x.val.support ∈ mixedEdge Δ (Set.range B.w.hom)ᶜ → TrialAt h W B n x) :
    r.GradeWeightFrames h W B n (B.μ.hom.lineMap D) := by
  obtain ⟨_,hf⟩ := ha
  obtain ⟨g,hg⟩ := r.compare_powers h W B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B)
  have hp := hf.pull_balanced W.snc B.μ (B.base_frames _)
  have hj := B.selected_frames (hg n).1
  have eq (p : Off (E₁)) : ((v₁) ^ n) ((ι₁) p) =
      ‖vals (g ^ n).val (B.sheetInv p)‖ * (baseWeight h W ^ n) (restrictMap B.μ W.edge p) := by
    have e := (hg n).2 (B.sheetInv p)
    rw [B.sheetInv_base,show B.activeOpen (B.sheetInv p) = (ι₁) p from
      Subtype.ext (B.sheetInv_active p)] at e
    exact e
  have hv (p : Off Δ) := pow_pos (r.resolvedWeight_pos h W B p) n
  have hc := r.griffiths_regularWeight h B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B) n
  have hv' (q : Off (E₁)) := pow_pos (baseWeight_pos h W (restrictMap B.μ W.edge q)) n
  have hedge : (E₁) = (Set.range B.w.hom)ᶜ := complement_of_square B.square
  apply r.gradeReading_of_markedTop h W B _ he
  refine hp.remove_mixed B.full_snc B.active_snc B.boundary.subset hv hv' hc hj eq ?_
  intro x hx
  rw [hedge] at hx
  exact hm x hx

end Sheet

section Reduction
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {start : FiniteImage (F.C.loopGroup r.b)}
    {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "Σₑ" => mixedEdge Δ (Set.range T.B.w.hom)ᶜ

theorem GraphReduction.of_mixed_trial (Q : r.GraphReduction h W n start T)
    (ht : ∀ y : T.B.Z.ratPt, y.val.support ∈ (Σₑ) → TrialAt h W T.B n y) :
    r.GraphDeepChoice h W n start T :=
  ⟨Q,r.gradeFrames_of_trial h W T.B Q.balanced Q.even ht⟩

open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
open Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
local notation "𝓟" => OffOn Δ Set.univ
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ

/-- One and the same finite set of points now handles the missing scalar
marking *and* local freeness of all required degrees on a surface. -/
theorem GraphReduction.marked_order_surface (Q : r.GraphReduction h W n start T)
    (hd : topologicalKrullDim T.B.Z.X ≤ 2) (x : 𝓟)
    (hm : ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → y.val.support ∉ (Σₑ) →
      r.BoundaryMeridians h T.B y)
    (ht : ∀ y ∈ T.mixedTestPoints hd, TrialAt h W T.B n y ∧
      ∀ d ≤ r.graphP₀ h n, (ℛ d).toMod.VBAt y)
    (hs : ∀ d ≤ r.graphP₀ h n, 1 < finrank ℂ ((ℛ d).valueSpace x) →
      ∀ y, lineSpan (ℛ d).toMod y = ⊤) :
    MarkedOrderSatDet (h := h) (T := T) (n := n) := by
  have hg := Q.of_mixed_trial (fun y hy ↦ (ht y ((Twisted.mem_mixedTestPoints hd y).mpr hy)).1)
  exact hg.ordinary_at_marked_order_surface hd x hm (fun d hle y hy ↦ (ht y hy).2 d hle) hs

end Reduction
end SelectedFrame.Restriction
end Positive.Active
end
