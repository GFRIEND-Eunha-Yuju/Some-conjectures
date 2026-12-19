import GenusTrial40
import GenusActiveRadius40
import GenusActiveRound40
import GenusBarrier40
/-! # Selected Griffiths markings for arbitrary real spectra on every sheet -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback PolyDisc
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj SheetModel.inc IsProjective.isProper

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

include r in
/-- At any centre, including a mixed crossing, round on the active axes
of the very chart chosen by the local system. The radius is the actual
reduced equation on that sheet, not that of the entire inverse boundary. -/
theorem trial_at_arbitrary (n : ℕ) (x : B.Z.ratPt) : TrialAt h W B n x := by
  let I := r.generalChart h B x
  obtain ⟨c,l,hc,hl⟩ := I.active_sheet_rounded n (I.active_equation (r.generalLogData h B x))
  let C := baseCocycle h W
  let w := fun p ↦ baseMetric h W (C.anchor p) p
  have hm : ∀ i p, p ∈ C.domain i → baseMetric h W i p = ‖vals (C.frame i).val p‖ ^ 2 * w p := by
    intro i p hi
    rw [C.value_frame hi]; exact baseMetric_glue h W _ _ _ hi (C.mem_anchor p)
  intro e
  exact C.trial_of_coefficients (restrictMap B.μ W.edge) (HolCocycle.hol_restrict B.μ W.edge)
    (T := (ι₀).lineMap ((β₀).lineMap (C.line ^ n))) (n := n) (B.base_frames _)
    (baseMetric h W) w hm e c l hc (hl e)

/-- All degrees, all sheet dimensions. No rational weight or unipotence
condition is used. The representative on the full boundary is unchanged. -/
theorem markedTop_arbitrary (n : ℕ) :
    ∃ N : B.Z.X.Line,
      Prolongs (E₁) ((ι₀).lineMap ((β₀).lineMap ((baseCocycle h W).line ^ n)))
        ((baseWeight h W ^ n) ∘ restrictMap B.μ W.edge) N ∧ r.MarkedTop h W B n N := by
  obtain ⟨N,hN,ht,hs⟩ := r.markedTop_real_criterion h W B (r.baseEstimate_arbitrary h W) n
  exact ⟨N,hN,hs (ht.mpr (fun x _ ↦ r.trial_at_arbitrary h W B n x))⟩

theorem gradeWeightFrames_arbitrary {n : ℕ} (he : Even n) :
    ∃ N, r.GradeWeightFrames h W B n N := by
  obtain ⟨N,_,hN⟩ := r.markedTop_arbitrary h W B n
  exact ⟨N,r.gradeReading_of_markedTop h W B hN he⟩
end Sheet

section
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}

theorem no_crossing_defect : ¬ CrossingDefect (h := h) (T := T) (n := n) := by
  rintro ⟨x,_,_,hx⟩
  exact hx (r.trial_at_arbitrary h W T.B n x)

/-- The remaining condition for the rounded order consists exactly of
local freeness and algebraization. The marking test has been discharged. -/
theorem rounded_order_iff_models (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) :
    RoundedOrder (h := h) (T := T) (n := n) ↔
      ¬ OccupiedDefect (h := h) (T := T) (n := n) ∧
      ¬ IntervalDefect (h := h) (T := T) (n := n) := by
  rw [rounded_order_iff hn he hl ha, and_iff_right no_crossing_defect]
end
#print axioms trial_at_arbitrary
#print axioms markedTop_arbitrary
#print axioms gradeWeightFrames_arbitrary
#print axioms no_crossing_defect
#print axioms rounded_order_iff_models
end SelectedFrame.Restriction
end Positive.Active
end
