import DengOrdinaryLowering

/-! # Interior differential and the horizontal period germ

The coordinate inverse, the grade membership of the source readout and the
contraction of the actual smaller-boundary arrow are produced simultaneously.
There is no choice of a derivative or of a lift among the inputs. -/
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

theorem sourceEval_grade (u : P₁ x) :
    N.sourceEval u ∈ (N.mark.q (logBranch N.active (N.coord x))).grade p := by
  obtain ⟨B,hB⟩ := (T i).bu x hi
  rw [← B.sum_repr u, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smulₛₗ, hB, N.sourceEval_u]
  exact Submodule.smul_mem _ _ (N.source_grade N rfl (N.fromRef_self (N.source j)))

theorem ordinary_period (hw : x ∈ logFrameLocus E w) :
    ∃ χ : Cn e → Z.ratPt, HolAt χ (logFrameCoords w x) ∧
      χ ∘ logFrameCoords w =ᶠ[𝓝 x] id ∧ logFrameCoords w ∘ χ =ᶠ[𝓝 (logFrameCoords w x)] id ∧
      let Φ := N.mark.periodAt (N.coord x) ∘ (N.coord ∘ χ)
      let q := logFrameCoords w x
      HAt Φ q ∧ (∀ u, N.sourceEval u ∈ (Φ q).grade p) ∧
      ∀ v : Cn e, ∀ u : P₁ x,
        fibrePair N.targetEval (ordinaryDirectional hw.2.chart v)
          (ordinaryTensorOff hD (mt (@s _) hx) B₁ (A.small.glue x u)) =
          lowering Φ q v (N.sourceEval u) := by
  obtain ⟨χ,hχ,hl,hr⟩ := (holIsoAt_logFrame w hw).exists_inverse
  refine ⟨χ,hχ,hl,hr,?_⟩
  intro Φ q
  have hq : χ q = x := hl.eq_of_nhds
  have hg : AnalyticAt ℂ (N.coord ∘ χ) q := N.analytic_coord hχ hq
  have ht : (N.coord ∘ χ) q = N.coord x := congrArg N.coord hq
  have hp : HAt (N.mark.periodAt (N.coord x)) ((N.coord ∘ χ) q) := by
    rw [ht]; exact N.mark.periodAt_horizontal N.mem_radius
  have hΦ : Φ q = N.mark.q (logBranch N.active (N.coord x)) := by
    rw [show Φ q = N.mark.periodAt (N.coord x) ((N.coord ∘ χ) q) from rfl, ht,
      N.mark.periodAt_center N.mem_radius]
  refine ⟨Horizontal.comp (f := fun y ↦ (N.mark.periodAt (N.coord x) y).fil)
    (φ := N.coord ∘ χ) hp hg, fun u => ?_, N.ordinary_lowering_all hD hE T A hw hχ hl⟩
  rw [hΦ]; exact N.sourceEval_grade T u

#print axioms sourceEval_grade
#print axioms ordinary_period
end BoxMarking.MatrixAt
end SelectedFrame.Restriction
end Positive.Active
end
