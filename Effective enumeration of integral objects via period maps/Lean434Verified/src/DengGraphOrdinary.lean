import DengGraphWordLast
import DengGraphWordCut

/-! # Comparison and clearing on the selected deep sheet

The input tests concern only the analytic bundles themselves. In particular
neither an algebraic Higgs map, a model of any graded piece, the initial
map, nor the terminal order is supplied by the caller. The last assertion
isolates the extra generation test needed for the general-type conclusion.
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
open PolyDisc Metric LocalFrames

/-- Descend the actual arrows on one cover, detect their stopping order in
its period domain, and clear the boundary in the terminal kernel. -/
theorem GraphDeepChoice.ordinary_at_marked_order (Q : r.GraphDeepChoice h W n start T)
    (x : 𝓟)
    (hb : ∀ d ≤ r.graphP₀ h n, ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → (ℛ d).toMod.VBAt y)
    (hs : ∀ d ≤ r.graphP₀ h n, 1 < finrank ℂ ((ℛ d).valueSpace x) →
      ∀ y, lineSpan (ℛ d).toMod y = ⊤) :
    ∃ (m : ℕ) (_ : r.graphP₀ h n = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg) (hi : i ≠ 0),
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) ∧
      (∀ y, Function.Injective (i y)) ∧ i.range = saturation i ∧
      (∀ y, Module.IsTorsionFree (T.B.Z.X.𝒪 y) (i.range.quotient y)) ∧
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let C := Chain.ofGrading B
      let k := C.lastOrder i hi
      C.p₀ = r.graphP₀ h n ∧ C.p₀ ≤ l ∧ C.Last i k ∧
      (∀ a, C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      (∃ y : 𝓟, r.markedSpan h T.B n k y ≠ ⊥) ∧
      (∀ (y : 𝓟) (u : Tg y.val.val), r.markedSpan h T.B n k y ≤ LinearMap.ker ((H₀) y u)) ∧
      (∀ a, k < a → ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      (∃ u, C.Cleared i T.B.active_snc l k u) ∧
      ∃ hv : (C.piece C.p₀).VB, T.B.kernelSpans B hv k →
        ∀ j : ProjectiveEmbedding T.B.Z.π, (⟨r,W,D,T,j⟩ : F.SectionModel l).Terminal := by
  have hp := Q.pos.trans_le (r.graphP₀_ge h n)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hj (j : Fin (m+2)) : j.val ≤ r.graphP₀ h n := hm.symm ▸ Nat.le_of_lt_succ j.isLt
  let A := fun j : Fin (m+2) ↦ Classical.choice
    ((r.degreeReadings_model_iff h W T.B n j.val x).mpr ⟨hb _ (hj j), hs _ (hj j)⟩)
  obtain ⟨f,i,hf,hi,hin,hsa,ht,he,hl,hv,hz⟩ := Q.descendedWords hm A
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  let C := Chain.ofGrading B
  have hmark := (last_order_iff_marked (T := T) (n := n) (h := h) C i hi hz _).mp rfl
  have hu := cleared_and_terminal (T := T) B i hi hl hv
  exact ⟨m,hm,A,f,i,hi,hf,hin,hsa,ht,he,hl,C.lastOrder_last i hi,hz,
    hmark.1,hmark.2.1,hmark.2.2,hu.1,hv,hu.2⟩
end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
