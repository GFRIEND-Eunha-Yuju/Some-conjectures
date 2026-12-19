import DengGraphWeightApplications
import DengGraphWeightQuotient
import DengVBAlgebraize

/-! # The saturated determinant and its algebraic model

The image is determined by the punctured direction, with no choice of
scalar in its definition. Its algebraization below uses the original compact
line, not an auxiliary twist; it does not require the ambient sheaf of
readings to be coherent, or to have a known algebraic model.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.AlgebraicBlocks
open FinitePresent
variable {Y : SchFT ℂ} [Smooth Y.π] [IsProjective Y.π]
local notation "ψ" => Y.π.anHolMap cxPt
variable {N : Y.X.Line} {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
theorem line_image (e : (Y.holLine cxPt N).toMod.Equiv F) :
    (∃ v : ModSh.Map (ψ) N.toMod F, v.IsBC) ∧ F.VB ∧ (∀ p, lineSpan F p = ⊤) := by
  let Q := (line (Y := Y) N).transport e
  exact ⟨⟨Q.u,Q.bc⟩, Q.bc.vb Q.vb, VBAlgebraize.analytic_span Q.vb.fp Q.bc⟩

theorem descend_line_nonzero (p : Y.ratPt) {B : ModSh.{0,0,0} Y.X.𝒪} (hB : B.VB)
    {v : ModSh.Map (ψ) B F} (hv : v.IsBC) {j : (Y.holLine cxPt N).toMod.Hom F}
    (hk : j.ker = ⊥) :
    ∃! i : N.toMod.Hom B, i ≠ 0 ∧ ((ψ).isBC_mapLine N).baseChange v i = j := by
  have hf := line_hom N hB v hv
  obtain ⟨i,hi⟩ := hf.2 j
  refine ⟨i,⟨?_,hi⟩,fun i' h' ↦ hf.1 (h'.2.trans hi.symm)⟩
  rintro rfl
  have he := ((ψ).isBC_mapLine N).baseChange_apply v 0 p (1 : Y.X.Os p.val.support)
  rw [hi] at he
  change j p (ψ p 1) = v p 0 at he
  rw [map_one,map_zero] at he
  exact (one_ne_zero : (1 : HolOs p) ≠ 0) ((j.ker_eq_bot.mp hk p) (he.trans (map_zero (j p)).symm) : (1 : HolOs p) = 0)
end Positive.Active.Deng.AlgebraicBlocks
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle Deng.AlgebraicBlocks
open scoped Deng.FilteredReadings
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V}

namespace SelectedFrame.Restriction
variable (r : F.Restriction) (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O) {A : SchFT ℂ} {π : A ⟶ P.O}
    {m : ℕ} (T : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "Δ" => T.boundary.divisor
local notation "P₊" => r.positiveLine h T
local notation "w₊" => r.positiveWeight h T
local notation "Ω" => Off Δ

open Deng.AlgebraicBlocks.FinitePresent
variable {n : ℕ} {N : T.Z.X.Line} {g : Ω → ℂ}
local notation "C∞" => r.gradeReadings h T n Set.univ
local notation "φ" => T.Z.π.anHolMap cxPt

/-- One and the same scalar and compact representative work for every
stalk. In particular the map and the saturated image are not chosen
independently. Uniqueness is asserted only after fixing the scalar. -/
def GradeEmbedded (n : ℕ) (N : T.Z.X.Line) : Prop :=
  ∃ g : Ω → ℂ, (∀ p, g p ≠ 0) ∧ r.GradeMarking h W T n N g ∧
    Presents Δ ((P₊)^n) N g (fun U v ↦ Adapted Δ U (MetricCocycle.length ((w₊)^n) v)) ∧
    ∃! j : (T.Z.holLine cxPt N).toMod.Hom (r.gradeReadings h T n Set.univ).toMod,
      r.gradeSheafMarked h T n N g j ∧ j.ker = ⊥ ∧ r.gradeImage h T n j.range ∧
      (∃ v : ModSh.Map (φ) N.toMod j.range.mod, v.IsBC) ∧ j.range.mod.VB ∧
      (∀ p, lineSpan j.range.mod p = ⊤) ∧
      ∀ y, Module.IsTorsionFree (HolOs y) (j.range.quotient y)

theorem GradeWeightFrames.embedded (hf : r.GradeWeightFrames h W T n N) :
    r.GradeEmbedded h W T n N := by
  obtain ⟨g,hn,hg,hm⟩ := hf.reading
  obtain ⟨j,⟨hj,hk,hi⟩,-⟩ := r.gradeSheaf_exact h T n hg
  obtain ⟨e,-⟩ := r.gradeImage_equiv h T n hg hi
  obtain ⟨hv,hb,hs⟩ := line_image (Y := T.Z) (N := N) e
  exact ⟨g,hn,hm,hg,j,⟨hj,hk,hi,hv,hb,hs,r.gradeImage_quotient_torsionFree h T n hi⟩,
    fun _ h' ↦ r.gradeSheafMarked_unique h T n h'.1 hj⟩

/-- No marking, prolongation or algebraic line is an input here. -/
theorem gradeEmbedded_of_gauge (hg : r.griffithsLogGauge h T) (k : ℕ) :
    ∃ N, r.GradeEmbedded h W T (2*k) N := by
  obtain ⟨N,hf⟩ := r.gradeReading_of_gauge h W T hg k
  exact ⟨N,hf.embedded r h W T⟩

theorem gradeEmbedded_of_markedTop (hm : r.MarkedTop h W T n N) (he : Even n) :
    r.GradeEmbedded h W T n N :=
  (r.gradeReading_of_markedTop h W T hm he).embedded r h W T

/-- Descent of the actual map, for *any* vector bundle model of the target.
The comparison is an equality after analytic base change; the resulting
algebraic map is unique and nonzero. -/
theorem GradeEmbedded.descend (hf : r.GradeEmbedded h W T n N)
    {B : ModSh.{0,0,0} T.Z.X.𝒪} (hB : B.VB)
    {v : ModSh.Map (φ) B (C∞).toMod} (hv : v.IsBC) :
    ∃ g : Ω → ℂ, (∀ p, g p ≠ 0) ∧ r.GradeMarking h W T n N g ∧
      ∃! i : N.toMod.Hom B, i ≠ 0 ∧
        r.gradeSheafMarked h T n N g (((φ).isBC_mapLine N).baseChange v i) ∧
        r.gradeImage h T n (((φ).isBC_mapLine N).baseChange v i).range := by
  obtain ⟨g,hn,hm,_,j,⟨hj,hk,hi,_⟩,-⟩ := hf
  obtain ⟨p⟩ := MetricCocycle.exists_off T.active_snc
  obtain ⟨i,⟨hne,he⟩,-⟩ := descend_line_nonzero (Y := T.Z) (N := N) p.val hB hv hk
  refine ⟨g,hn,hm,i,⟨hne,by rwa [he],by rwa [he]⟩,?_⟩
  intro i' hi'
  apply (line_hom N hB v hv).1
  exact (r.gradeSheafMarked_unique h T n hi'.2.1 hj).trans he.symm

end SelectedFrame.Restriction
open Deng.SmoothMetric Deng.SatSingular OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  FinitePatch.ne FinitePatch.irr IsProjective.isProper
open Bridge434.Jac OAI.NumberTheory.EffectiveVojta
namespace SelectedFrame.SectionModel
open Higgs Restriction GriffithsPatch
variable {l : ℕ} (X : F.SectionModel (l+1)) (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "D₁" => X.T.B.boundary.divisor
local notation "μ₁" => X.T.B.μ
local notation "E₁" => X.T.B.μ.hom ⁻¹' X.W.edge

variable {e : ℕ} {a : Cn e ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}
variable {d : ℕ} {A : X.W.T.X.Line}

theorem GradePullback.embedded (H : X.GradePullback h d A) (k : ℕ) (he : Even (d*k)) :
    X.r.GradeEmbedded h X.W X.T.B (d*k) (((μ₁).hom.lineMap A)^k) :=
  (H.even k he).embedded X.r h X.W X.T.B

theorem GradePullback.embedded_twice (H : X.GradePullback h d A) (k : ℕ) :
    X.r.GradeEmbedded h X.W X.T.B (2*(d*k)) (((μ₁).hom.lineMap A)^(2*k)) :=
  (H.twice X h k).embedded X.r h X.W X.T.B

theorem gradeEmbedded_curve (hg : RationalBaseEstimate h X.W)
    (hd : topologicalKrullDim P.O.X = 1) :
    ∃ (d : ℕ) (A : X.W.T.X.Line), X.GradePullback h d A ∧ Big A ∧
      ∀ k : ℕ, Even (d*k) → X.r.GradeEmbedded h X.W X.T.B (d*k) (((μ₁).hom.lineMap A)^k) ∧
        (0 < k → Big (((μ₁).hom.lineMap A)^k)) := by
  obtain ⟨d,A,hp,hb,hall⟩ := X.gradeReading_curve h hg hd
  exact ⟨d,A,hp,hb,fun k he ↦ ⟨hp.embedded X h k he,hall k⟩⟩

theorem gradeEmbedded_of_smooth {η : Form X.W.T.ratPt} (hs : SmoothMarked h X.W d A η)
    (hp : 0 < d) (hd : IsClosed (E₁ \ D₁) ∨ X.r.griffithsLogGauge h X.T.B) :
    Big A ∧ ∀ k : ℕ, Even (d*k) → X.r.GradeEmbedded h X.W X.T.B (d*k) (((μ₁).hom.lineMap A)^k) ∧
        (0 < k → Big (((μ₁).hom.lineMap A)^k)) := by
  obtain ⟨hc,hb,hall⟩ := X.gradeReading_of_smooth h hs hp hd
  exact ⟨hb,fun k he ↦ ⟨hc.embedded X h k he,hall k⟩⟩

end SelectedFrame.SectionModel
end Positive.Active
end
