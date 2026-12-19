import DengMatrixChange
import DengActiveOff

/-! # Ordinary contractions of the active arrow on marked boxes

On the complement of the full divisor we compare the ordinary cotangent
contraction of the smaller-boundary arrow with the horizontal lowering map
of a local branch. The result is computed on the original stalk columns.
-/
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

theorem ordinary_lowering (hw : x ∈ logFrameLocus E w) (hι : HolAt ι (logFrameCoords w x))
    (hl : ι ∘ logFrameCoords w =ᶠ[𝓝 x] id) (v : Cn e) (j : Fin (T i).r) :
    fibrePair N.targetEval (ordinaryDirectional hw.2.chart v)
      (ordinaryTensorOff hD (mt (@s _) hx) B₁ (A.small.glue x ((T i).u j x))) =
      lowering (N.mark.periodAt (N.coord x) ∘ (N.coord ∘ ι)) (logFrameCoords w x) v (N.source j) := by
  exact (A.weight_test hD hE hx T i hi hw.2 N.targetEval v j).trans
    (N.test_marked hE hw hι hl N.targetEval (LinearEquiv.refl ℂ (Cn k)) N.targetEval_v v j)

/-- The comparison holds for every germ, not just the frame columns. -/
theorem ordinary_lowering_all (hw : x ∈ logFrameLocus E w) (hι : HolAt ι (logFrameCoords w x))
    (hl : ι ∘ logFrameCoords w =ᶠ[𝓝 x] id) (v : Cn e) (u : P₁ x) :
    fibrePair N.targetEval (ordinaryDirectional hw.2.chart v)
      (ordinaryTensorOff hD (mt (@s _) hx) B₁ (A.small.glue x u)) =
      lowering (N.mark.periodAt (N.coord x) ∘ (N.coord ∘ ι)) (logFrameCoords w x) v (N.sourceEval u) := by
  obtain ⟨B, hB⟩ := (T i).bu x hi
  rw [← B.sum_repr u]
  simp only [map_sum, map_smul, map_smulₛₗ, hB, N.sourceEval_u,
    N.ordinary_lowering hD hE T A hw hι hl v]

#print axioms ordinary_lowering_all
#print axioms ordinary_lowering
end BoxMarking.MatrixAt
end SelectedFrame.Restriction
end Positive.Active
end
