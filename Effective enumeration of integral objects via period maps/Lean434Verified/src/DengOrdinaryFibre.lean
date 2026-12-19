import DengOrdinaryPeriod
import DengGradedFrame

/-! # On the interior the stalk maps see the whole graded fibre

The pair of semilinear readouts comes from actual bases, including when
either graded rank is zero. The contraction is a functional on the whole
target stalk, not a choice of extension from the image of the arrow. -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent Q478.Twelve.PolarizedDifferential Deng.BlockRead

namespace BoxMarking.MatrixAt
open AlgebraicBlocks OAI.NumberTheory.Transcendence.PeriodRelations.Picard
variable {r h a} {e : ℕ} {p : ℤ} {Z : SchFT ℂ} {D E : Set Z.X}
    {P₁ B₁ : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    {x : Z.ratPt} {hx : x.val.support ∉ E} {s : D ⊆ E}
    {I : Type} (hD : SNC Z.π D) (hE : SNC Z.π E) (T : I → WeightChart E P₁ B₁ V₁ V₂)
    {hv : (B₁.tensor ((Z.π.anHolMap cxPt).pullMod (logCotangent Z.π E))).VB}
    {hc : ∀ x, ∃ i, x ∈ (T i).U} {ho : LocalMatrix.Compatible (fun i ↦ (T i).matrix hE) E}
    (A : ActiveLift (Y := Z) (P := P₁) (B := B₁) s
      (LocalMatrix.arrow (fun i ↦ (T i).matrix hE) hE hv hc ho))
    {i : I} {hi : x ∈ (T i).U} (N : MatrixAt r h a p (T i) hx hi)
    {w : Fin e → Z.X.Raw} {ι : Cn e → Z.ratPt}


set_option maxHeartbeats 580000

theorem source_independent : LinearIndependent ℂ N.source := by
  unfold source
  simp only [QuotColumns.readAt, ProjectedFrame.read_single]
  exact (N.X.projected N.pos N.le).ind _ (logBranch_mem N.mem)

theorem sourceEval_span : Submodule.span ℂ (Set.range N.sourceEval) =
    (N.mark.q (logBranch N.active (N.coord x))).grade p := by
  obtain ⟨B,hB⟩ := (T i).bu x hi
  rw [← GradedFrame.span_read_basis B N.sourceEval]
  simp only [hB, N.sourceEval_u, source, QuotColumns.readAt, ProjectedFrame.read_single]
  exact (N.X.projected N.pos N.le).span _ (logBranch_mem N.mem)

theorem targetEval_span : Submodule.span ℂ (Set.range N.targetEval) =
    (N.mark.q (logBranch N.active (N.coord x))).grade (p-1) := by
  obtain ⟨B,hB⟩ := (T i).bv x hi
  rw [← GradedFrame.span_read_basis B N.targetEval]
  simp only [hB, N.targetEval_v, target, QuotColumns.readAt, ProjectedFrame.read_single]
  exact (N.Y.projected N.pos N.le).span _ (logBranch_mem N.mem)

local notation "Λ" => RingSh.Map.pullMod (Z.π.anHolMap cxPt) (logCotangent Z.π D)

include hD in
theorem contracted_period (hw : x ∈ logFrameLocus E w) :
    ∃ χ : Cn e → Z.ratPt, HolAt χ (logFrameCoords w x) ∧
      χ ∘ logFrameCoords w =ᶠ[𝓝 x] id ∧ logFrameCoords w ∘ χ =ᶠ[𝓝 (logFrameCoords w x)] id ∧
      let Φ := N.mark.periodAt (N.coord x) ∘ (N.coord ∘ χ)
      let q := logFrameCoords w x
      HAt Φ q ∧ Submodule.span ℂ (Set.range N.sourceEval) = (Φ q).grade p ∧
      Submodule.span ℂ (Set.range N.targetEval) = (Φ q).grade (p-1) ∧
      ∀ v : Cn e, ∃ d : (B₁.tensor Λ) x →ₛₗ[fibreEval x] Cn k,
        ∀ u : P₁ x, d (A.small.glue x u) = lowering Φ q v (N.sourceEval u) := by
  obtain ⟨χ,hχ,hl,hr,hΦ,_,hd⟩ := N.ordinary_period hD hE T A hw
  refine ⟨χ,hχ,hl,hr,?_⟩
  intro Φ q
  have hq : χ q = x := hl.eq_of_nhds
  have he : Φ q = N.mark.q (logBranch N.active (N.coord x)) := by
    change N.mark.periodAt (N.coord x) (N.coord (χ q)) = _
    rw [hq,N.mark.periodAt_center N.mem_radius]
  refine ⟨hΦ,?_,?_,fun v => ?_⟩
  · rw [he]; exact N.sourceEval_span T
  · rw [he]; exact N.targetEval_span T
  · exact ⟨(fibrePair N.targetEval (ordinaryDirectional hw.2.chart v)).comp
      (ordinaryTensorOff hD (mt (@s _) hx) B₁).toLinearMap,hd v⟩

#print axioms source_independent
#print axioms sourceEval_span
#print axioms targetEval_span
#print axioms contracted_period
end BoxMarking.MatrixAt
end SelectedFrame.Restriction
end Positive.Active
end
