import DengGraphWordMark
import DengGraphLogActs

/-! # Algebraic stopping order and the marked period words

The adjacent arrows are obtained by descent of the actual logarithmic
operators. The only bundle data here are models for the grades. No chosen
operator, order, or generation of a terminal kernel is an input.
-/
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
section Adjacent
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {start : FiniteImage (F.C.loopGroup r.b)}
    {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
open ImmersedPolarized Q478.Twelve.PolarizedDifferential
local notation "H₀" => r.readingHiggs h T.B n
local notation "C∞" => r.gradeReadings h T.B n Set.univ
local notation "Ω" => Off Δ
open Deng.FilteredReadings.Coframe

theorem adjacent_log_actions (j : Fin (m+1)) :
    LocallyActs (ℛ j.succ.val) (ℛ j.castSucc.val) (H₀) := by
  have ha := r.readingHiggs_locallyActs h T.B n (j.succ.val : ℤ)
  have he : (j.succ.val : ℤ) - 1 = (j.castSucc.val : ℤ) := by
    change (((j.val + 1 : ℕ) : ℤ) - 1) = (j.val : ℤ)
    rw [Int.natCast_succ, add_sub_cancel_right]
  rw [he] at ha
  exact ha

/-- Compute *all* the zeros of the descended arrows, including orders
above the algebraic length. The marking and the comparisons are on the
very same bundle, not independent choices of algebraic models. -/
theorem GraphDeepChoice.descendedWords (Q : r.GraphDeepChoice h W n start T)
    (hm : r.graphP₀ h n = m+1) (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod) :
    ∃ (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg),
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) ∧
      i ≠ 0 ∧ (∀ y, Function.Injective (i y)) ∧ i.range = saturation i ∧
      (∀ y, Module.IsTorsionFree (T.B.Z.X.𝒪 y) (i.range.quotient y)) ∧
      let C := Chain.ofGrading (gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f)
      C.p₀ = r.graphP₀ h n ∧ C.p₀ ≤ l ∧ (C.piece C.p₀).VB ∧
      ∀ k, C.κ i k = 0 ↔ ∀ x : 𝓟, r.markedSpan h T.B n k x = ⊥ := by
  let B := fun j : Fin (m+2) ↦ ℛ j.val
  have ha := fun j : Fin (m+1) ↦ adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j
  have hd := fun j : Fin (m+1) ↦ LocalArrow.descend (A j.succ) (A j.castSucc)
    (logCotangent_vb T.B.active_snc) ((ha j).toLocalArrow T.B.active_snc)
  let f := fun j ↦ (hd j).exists.choose
  have hf := fun j ↦ (hd j).exists.choose_spec
  obtain ⟨i,g,hi,hin,hsa,ht,hg,-,hread⟩ := Q.marked_initial hm (A (Fin.last (m+1)))
  let C := Chain.ofGrading (gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f)
  have he : C.p₀ = r.graphP₀ h n :=
    (gradingOfBlocks_spec (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f).1.trans hm.symm
  refine ⟨f,i,hf,hi,hin,hsa,ht,he,he.le.trans Q.length,
    gradingOfBlocks_last_vb (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f,?_⟩
  intro k
  by_cases hk : k ≤ C.p₀
  · refine (WordRead.log_κ_iff T.B.active_snc B A (H₀) ha f hf i k hk).trans ?_
    apply forall_congr'
    intro x
    refine Iff.trans ?_ (markedSpan_eq_bot_iff (r := r) (h := h) (T := T) (n := n) k x).symm
    apply forall_congr'
    intro s
    apply forall_congr'
    intro _
    have e : (B (Fin.last (m+1))).offLinear x ((A (Fin.last (m+1))).u x.val.val
        (i x.val.val.val.support (1 : T.B.Z.X.𝒪 x.val.val.val.support))) =
        g x.val • r.gradeReading h T.B n Set.univ 1 x := hread x
    rw [e, map_smul, smul_eq_zero, or_iff_right (hg x.val)]
    rfl
  have hk' := not_le.mp hk
  refine iff_of_true (C.κ_above i hk') ?_
  intro x
  apply (markedSpan_eq_bot_iff (r := r) (h := h) (T := T) (n := n) k x).mpr
  rintro s rfl
  exact r.markedIterate_zero h T.B n x s (he ▸ hk' : r.graphP₀ h n < s.length)
end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
