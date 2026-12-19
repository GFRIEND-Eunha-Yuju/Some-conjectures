import GenusRealBig40
import DengGraphOrdinary
import DengInteriorArrow
import DengDetExtension

/-! # Terminal order of a rounded marking

Unlike the balanced case, the line pulled back from the base need not coincide
with the saturated line upstairs. We retain the two lines and the nonzero map
between them. Precomposition preserves *all* vanishing orders. In particular
no saturation of the pullback inclusion is asserted here.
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
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} 
    {T : r.Twisted W D l} {N : T.B.Z.X.Line}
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

open private unit_frame from DengGraphWordMark

private theorem comp_vanish {X : Scheme.{0}} [IsIntegral X] {M U : ModSh.{0,0,0} X.𝒪}
    {A B : X.Line} (C : Chain M U) (j : A.toMod.Hom B.toMod) (hj : j ≠ 0)
    (i : B.toMod.Hom U) (k : ℕ) (hv : ((C.piece k).tensor (power M k)).VB) :
    C.κ (i.comp j) k = 0 ↔ C.κ i k = 0 := by
  have he (a : ℕ) : C.κ (i.comp j) a = (C.κ i a).comp j := by
    induction a with
    | zero => rfl
    | succ a ih => rw [Chain.κ,Chain.κ,ih,ModSh.Hom.comp_assoc]
  rw [he]
  constructor
  · exact fun hz ↦ by_contra fun hn ↦ (TopIdentify.transport hv j hj (C.κ i k) hn).1 hz
  · intro hz
    rw [hz]; exact ModSh.Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ rfl)

private theorem marked_line_one (A : Realization (C∞).toMod) (i : N.toMod.Hom A.alg)
    (g : Ω → ℂ) (hm : r.gradeSheafMarked h T.B n N g (((φ).isBC_mapLine N).baseChange A.u i))
    (p : 𝓟) : (C∞).offLinear p (A.u p.val.val (i p.val.val.val.support
      (1 : T.B.Z.X.𝒪 p.val.val.val.support))) = g p.val • r.gradeReading h T.B n Set.univ 1 p := by
  refine unit_frame (C∞) A i p (g p.val) (r.gradeReading h T.B n Set.univ 1 p) ?_
  intro t ht
  exact (C∞).offValue_rep p (hm _ _ ht).symm

/-- Choose the saturated inclusion in the prescribed block without forgetting
its comparison with the distinguished vector in the actual period frames. -/
private theorem line_initial (Q : r.GradeWeightFrames h W T.B n N)
    (hm : r.graphP₀ h n = m) (A : Realization (ℛ m).toMod) :
    ∃ (i : N.toMod.Hom A.alg) (g : Ω → ℂ), i ≠ 0 ∧ (∀ y, Function.Injective (i y)) ∧
      i.range = saturation i ∧ (∀ y, Module.IsTorsionFree (T.B.Z.X.𝒪 y) (i.range.quotient y)) ∧
      (∀ y, g y ≠ 0) ∧ r.GradeMarking h W T.B n N g ∧
      ∀ p : 𝓟, (ℛ m).offLinear p (A.u p.val.val (i p.val.val.val.support
        (1 : T.B.Z.X.𝒪 p.val.val.val.support))) = g p.val • r.gradeReading h T.B n Set.univ 1 p := by
  subst m
  obtain ⟨g,hn,hm,i,⟨hi,ha,_,hin,hs,ht⟩,-⟩ := (Q.embedded r h W T.B).saturated r h W T.B A.vb A.bc
  exact ⟨i,g,hi,hin,hs,ht,hn,hm,marked_line_one A i g ha⟩

/-- Compute *all* the zeros of the descended arrows, including orders
above the algebraic length. The marking and the comparisons are on the
very same bundle, not independent choices of algebraic models. -/
private theorem line_words (Q : r.GradeWeightFrames h W T.B n N) (hlen : r.graphP₀ h n ≤ l)
    (hm : r.graphP₀ h n = m+1) (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod) :
    ∃ (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : N.toMod.Hom (A (Fin.last (m+1))).alg),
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
  obtain ⟨i,g,hi,hin,hsa,ht,hg,-,hread⟩ := line_initial Q hm (A (Fin.last (m+1)))
  let C := Chain.ofGrading (gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f)
  have he : C.p₀ = r.graphP₀ h n :=
    (gradingOfBlocks_spec (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f).1.trans hm.symm
  refine ⟨f,i,hf,hi,hin,hsa,ht,he,he.le.trans hlen,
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
/-- Entry point retaining a saturated inclusion on the prolonged line and the
comparison with the pullback. The determinant is computed on the latter. -/
def RoundedOrder : Prop :=
    ∃ (m : ℕ) (_ : r.graphP₀ h n = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (N : T.B.Z.X.Line) (j : (Λ).toMod.Hom N.toMod)
      (u : N.toMod.Hom (A (Fin.last (m+1))).alg) (hi : u.comp j ≠ 0),
      r.GradeWeightFrames h W T.B n N ∧ j ≠ 0 ∧
      (∀ y, Function.Injective (j y)) ∧
      (∀ p : Off (T.B.μ.hom ⁻¹' W.edge), Function.Bijective (j p.val.val.support)) ∧
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) ∧
      (∀ y, Function.Injective (u y)) ∧ u.range = saturation u ∧
      (∀ y, Module.IsTorsionFree (T.B.Z.X.𝒪 y) (u.range.quotient y)) ∧
      let i := u.comp j
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let C := Chain.ofGrading B
      let k := C.lastOrder i hi
      C.p₀ = r.graphP₀ h n ∧ ∃ hlen : C.p₀ ≤ l, C.Last i k ∧
      (∀ a, C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      (∃ y : 𝓟, r.markedSpan h T.B n k y ≠ ⊥) ∧
      (∀ (y : 𝓟) (u : Tg y.val.val), r.markedSpan h T.B n k y ≤ LinearMap.ker ((H₀) y u)) ∧
      (∀ a, k < a → ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      (∃ u, C.Cleared i T.B.active_snc l k u) ∧
      ∃ hv : (C.piece C.p₀).VB, Approximable (T.lastSatDet B i hi hlen hv)⁻¹ →
        Big (canonical T.B.Z.π) ∧ r.HasSheet

theorem rounded_order (hn : 0 < n) (hlen : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) (Q : r.GradeWeightFrames h W T.B n N)
    (x : 𝓟)
    (hb : ∀ d ≤ r.graphP₀ h n, ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → (ℛ d).toMod.VBAt y)
    (hs : ∀ d ≤ r.graphP₀ h n, 1 < finrank ℂ ((ℛ d).valueSpace x) →
      ∀ y, lineSpan (ℛ d).toMod y = ⊤) :
    RoundedOrder (h := h) (T := T) (n := n) := by
  have hp := hn.trans_le (r.graphP₀_ge h n)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hj (j : Fin (m+2)) : j.val ≤ r.graphP₀ h n := hm.symm ▸ Nat.le_of_lt_succ j.isLt
  let A := fun j : Fin (m+2) ↦ Classical.choice
    ((r.degreeReadings_model_iff h W T.B n j.val x).mpr ⟨hb _ (hj j), hs _ (hj j)⟩)
  obtain ⟨f,u,hf,hu,hin,hsa,ht,he,hl,hv,hz⟩ := line_words Q hlen hm A
  obtain ⟨j,hj,hji,hjb⟩ := r.interior_of_upper h W T.B ha Q.marked
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  let C := Chain.ofGrading B
  let i := u.comp j
  have hi : i ≠ 0 := (TopIdentify.transport (A (Fin.last (m+1))).vb j hj u hu).1
  have hw (a : ℕ) : C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥ := by
    refine Iff.trans ?_ (hz a)
    by_cases hk : a ≤ C.p₀
    · exact comp_vanish C j hj u a ((grading_piece_vb B hv a hk).tensor (power_vb (logCotangent_vb T.B.active_snc) a))
    · exact iff_of_true (C.κ_above i (not_le.mp hk)) (C.κ_above u (not_le.mp hk))
  have hmark := (last_order_iff_marked (T := T) (n := n) (h := h) C i hi hw _).mp rfl
  have hc := (cleared_and_terminal (T := T) B i hi hl hv).1
  refine ⟨m,hm,A,f,N,j,u,hi,Q,hj,hji,hjb,hf,hin,hsa,ht,he,hl,C.lastOrder_last i hi,hw,
    hmark.1,hmark.2.1,hmark.2.2,hc,hv,?_⟩
  intro hdet
  have hbig := T.big_of_sat_det_dual B i hi hl hv hdet
  obtain ⟨ι,hι,g,hg⟩ := T.B.proj.embedding
  let _ := Fintype.ofFinite ι
  let p : ProjectiveEmbedding T.B.Z.π := ⟨ι,_,(Fintype.equivFin ι).symm,g,hg⟩
  exact ⟨hbig,T.hasSheet_of_section p ((T.hyperplane_iff p).mpr hbig)⟩

#print axioms rounded_order
end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
