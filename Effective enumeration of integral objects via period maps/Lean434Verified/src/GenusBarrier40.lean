import GenusInterval40
import GenusMarkOff40
/-! # Actual obstructions on a common real-weight refinement -/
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
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
local notation "Σₑ" => mixedEdge Δ (Set.range T.B.w.hom)ᶜ

/-- Failure at a specified crossing of the two divisors. -/
def CrossingDefect : Prop :=
  ∃ x : T.B.Z.ratPt, x.val.support ∈ (Σₑ) ∧ 1 < Order.coheight x.val.support ∧
    ¬ TrialAt h W T.B n x

/-- The three local/global tests are necessary as well as sufficient for the
rounded marked order. No unipotence, rationality or slope hypotheses. -/
theorem rounded_order_iff (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) :
    RoundedOrder (h := h) (T := T) (n := n) ↔
      ¬ CrossingDefect (h := h) (T := T) (n := n) ∧
      ¬ OccupiedDefect (h := h) (T := T) (n := n) ∧
      ¬ IntervalDefect (h := h) (T := T) (n := n) := by
  obtain ⟨_,_,heq,_⟩ := r.markedTop_real_criterion h W T.B (estimate_from_periods h W) n
  constructor
  · rintro ⟨m,hm,A,_,N,_,_,_,Q,_⟩
    refine ⟨?_,simultaneous_models_iff.mp ?_⟩
    · rintro ⟨x,hx,_,ht⟩
      exact ht (heq.mp ⟨N,Q.marked⟩ x hx)
    intro d hd
    exact ⟨A ⟨d,by omega⟩⟩
  · rintro ⟨hc,hv,hs⟩
    obtain ⟨N,hN⟩ := heq.mpr (fun x hx ↦ by_contra fun ht ↦
      hc ⟨x,hx,(mixedEdge_sheet W T.B).2.1 _ hx,ht⟩)
    obtain ⟨x⟩ := exists_off T.B.active_snc
    have hf := free_of_no_occupied_defect hv
    exact rounded_order (T := T) hn hl ha (r.gradeReading_of_markedTop h W T.B hN he)
      ⟨x,trivial⟩ (fun d hd y _ ↦ hf d hd y) (fun d hd _ ↦ span_of_no_interval_defect hf hs d hd)

/-- Failure excludes every residual line quotient of the true last exterior
power, even before paying the divisorial cost of saturation. -/
def ExteriorDefect : Prop :=
    ∃ (m : ℕ) (_ : r.graphP₀ h n = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg) (hi : i ≠ 0),
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) ∧
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let C := Chain.ofGrading B
      (∀ a, C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      ∃ (hlen : C.p₀ ≤ l) (hv : (C.piece C.p₀).VB),
        let R := T.lastRank B i hi hlen hv
        let I := T.lastImage B i hi hlen hv
        let L := T.lastDet B i hi hlen hv
        let S := T.lastSatDet B i hi hlen hv
        let Q := T.B.twist D l
        0 < R ∧ Eff (S / L) ∧
        (∀ M : T.B.Z.X.Line, ∀ v : (I.exterior R).Hom M.toMod, v ≠ 0 → ¬ Big (Q ^ R / M)) ∧
        (∀ b d : ℕ, b < R * d → ¬ Approximable (Q ^ b / L ^ d) ∧ ¬ Approximable (Q ^ b / S ^ d)) ∧
        ¬ Approximable L⁻¹ ∧ ¬ Approximable S⁻¹

theorem exterior_defect_of_order (ho : RoundedOrder (h := h) (T := T) (n := n))
    (bad : ¬ r.HasSheet) : ExteriorDefect (h := h) (T := T) (n := n) := by
  obtain ⟨m,hm,A,f,N,j,u,hi,_,_,_,_,hf,_,_,_,_,hl,_,hw,_,_,_,_,hv,_⟩ := ho
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  let i := u.comp j
  have hb : ¬ Big (canonical T.B.Z.π) := fun hbig ↦
    bad ⟨T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
      T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,hbig⟩
  refine ⟨m,hm,A,f,i,hi,hf,hw,hl,hv,T.lastRank_pos B i hi hl hv,
    T.lastSatDet_div_lastDet B i hi hl hv,?_,?_,mt (T.big_of_det_dual B i hi hl hv) hb,
    mt (T.big_of_sat_det_dual B i hi hl hv) hb⟩
  · exact fun M v hne hbig ↦ hb (T.big_of_residual B i hi hl hv
      ((T.last_residual_iff B i hi hl hv).mpr ⟨M,v,hne,hbig⟩))
  · exact fun _ _ hlt ↦ ⟨mt (T.big_of_det_slope B i hi hl hv hlt) hb,
      mt (T.big_of_sat_det_slope B i hi hl hv hlt) hb⟩

/-- If the marking and all blocks exist the obstruction concerns the actual
terminal image, not the determinant of a larger kernel. -/
def SheetBarrier : Prop :=
  CrossingDefect (h := h) (T := T) (n := n) ∨
  OccupiedDefect (h := h) (T := T) (n := n) ∨
  IntervalDefect (h := h) (T := T) (n := n) ∨
  RoundedOrder (h := h) (T := T) (n := n) ∧ ExteriorDefect (h := h) (T := T) (n := n)

theorem barrier_of_no_sheet (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) (bad : ¬ r.HasSheet) : SheetBarrier (h := h) (T := T) (n := n) := by
  refine or_iff_not_imp_left.mpr fun hc ↦ or_iff_not_imp_left.mpr fun hv ↦
    or_iff_not_imp_left.mpr fun hs ↦ ?_
  have ho := (rounded_order_iff (T := T) hn he hl ha).mpr ⟨hc,hv,hs⟩
  exact ⟨ho,exterior_defect_of_order ho bad⟩
end

#print axioms rounded_order_iff
#print axioms exterior_defect_of_order
#print axioms barrier_of_no_sheet
end SelectedFrame.Restriction
end Positive.Active
end
