import DengGraphWeightEmbedded
import DengGraphReadFree
import DengReflectSaturation

/-! # Algebraization of the marked inclusion in the actual initial piece

The hypothesis on the analytic bundle is local only at the boundary. The
other test is analytic generation by twisted global sections. The reverse
implication works even if a different algebraic arrow has been chosen: it
only uses the ambient comparison. Image saturation holds at every scheme
point, not just at supports of complex points.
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
open Deng.TorsionDet

/-- Off the divisor the actual Hodge-theoretic charts already supply the
required free neighbourhoods. -/
theorem gradeReadings_vb_iff (n : ℕ) :
    (r.gradeReadings h T n Set.univ).toMod.VB ↔
      ∀ y : T.Z.ratPt, y.val.support ∈ Δ → (r.gradeReadings h T n Set.univ).toMod.VBAt y := by
  refine ⟨fun hv y _ ↦ hv y, fun hb y ↦ ?_⟩
  by_cases hy : y.val.support ∈ Δ
  · exact hb y hy
  obtain ⟨d,hd⟩ := r.gradeReadings_freeAt_off h T n y hy
  exact ⟨Fin d, inferInstance, hd⟩

/-- The fixed marking selects a unique nonzero saturated algebraic map into
*any* compatible algebraic vector bundle. Its analytification has the exact
prescribed image, including at the boundary. -/
theorem GradeEmbedded.saturated (hf : r.GradeEmbedded h W T n N)
    {B : ModSh.{0,0,0} T.Z.X.𝒪} (hB : B.VB)
    {v : ModSh.Map (φ) B (C∞).toMod} (hv : v.IsBC) :
    ∃ g : Ω → ℂ, (∀ p, g p ≠ 0) ∧ r.GradeMarking h W T n N g ∧
      ∃! i : N.toMod.Hom B, i ≠ 0 ∧
        r.gradeSheafMarked h T n N g (((φ).isBC_mapLine N).baseChange v i) ∧
        r.gradeImage h T n (((φ).isBC_mapLine N).baseChange v i).range ∧
        (∀ x : T.Z.X, Function.Injective (i x)) ∧ i.range = saturation i ∧
        ∀ x : T.Z.X, Module.IsTorsionFree (T.Z.X.𝒪 x) (i.range.quotient x) := by
  obtain ⟨g,hn,hm,_,j,⟨hj,hk,hi,_,_,_,ht⟩,-⟩ := hf
  obtain ⟨i,⟨hne,he,hrest⟩,-⟩ := ReflectSaturation.algebraize_line (Y := T.Z) N hB hv j hk ht
  refine ⟨g,hn,hm,i,⟨hne,by rwa [he],by rwa [he],hrest⟩,?_⟩
  intro i' hi'
  apply (line_hom N hB v hv).1
  exact (r.gradeSheafMarked_unique h T n hi'.2.1 hj).trans he.symm

/-- A necessary and sufficient test for the actual marked saturated model.
No algebraic comparison or lift of the determinant arrow is an input on the
right. In particular the test is independent of the choice of marking. -/
theorem GradeEmbedded.model_iff (hf : r.GradeEmbedded h W T n N) :
    (∃ (B : ModSh.{0,0,0} T.Z.X.𝒪) (v : ModSh.Map (φ) B (C∞).toMod), B.VB ∧ v.IsBC ∧
      ∃ g : Ω → ℂ, (∀ p, g p ≠ 0) ∧ r.GradeMarking h W T n N g ∧
        ∃! i : N.toMod.Hom B, i ≠ 0 ∧
          r.gradeSheafMarked h T n N g (((φ).isBC_mapLine N).baseChange v i) ∧
          r.gradeImage h T n (((φ).isBC_mapLine N).baseChange v i).range ∧
          (∀ x : T.Z.X, Function.Injective (i x)) ∧ i.range = saturation i ∧
          ∀ x : T.Z.X, Module.IsTorsionFree (T.Z.X.𝒪 x) (i.range.quotient x)) ↔
      (∀ y : T.Z.ratPt, y.val.support ∈ Δ → (C∞).toMod.VBAt y) ∧
      (∀ y : T.Z.ratPt, lineSpan (C∞).toMod y = ⊤) := by
  constructor
  · rintro ⟨B,v,hB,hv,-⟩
    exact ⟨fun y _ ↦ hv.vb hB y, VBAlgebraize.analytic_span hB.fp hv⟩
  rintro ⟨hb,hs⟩
  have hv := (r.gradeReadings_vb_iff h W T n).mpr hb
  obtain ⟨P⟩ := (presentation_iff_lineSpan hv).mpr hs
  let A := P.realize hv
  exact ⟨A.alg,A.u,A.vb,A.bc,hf.saturated r h W T A.vb A.bc⟩

end SelectedFrame.Restriction
end Positive.Active
end
