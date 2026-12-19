import DengGraphGradeGlobal
import DengGraphIndices
import DengGraphHomogeneous
import DengGraphNorm
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D
namespace ResolvedPluckerChart
variable {r h D} (I K : r.ResolvedPluckerChart h D) {p : D.Z.ratPt}
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ) {x : {z : D.Z.ratPt // z.val.support ∉ D.boundary.divisor}}
local notation "u₊" => r.graphGradeRanks h
local notation "d₊" => r.graphStepRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "p₊" => index n (w₊) (u₊)

/-! # Realizing the Griffiths power by a holomorphic tensor of the exact grade

The two alternating decompositions have different slot types. We identify
neither the slots nor the two vectors. We prove that the graph realization
has the same bidegree, Hodge length and frame change, directly in its own
ambient tensor space. This gives holomorphic flat representatives without
assuming a holomorphic Hodge splitting. -/
local notation "δ₊" => graphSizes n (S₊) (d₊)
local notation "ι₊" => Slots (δ₊)

def normalizedGraph (s : (HolSheaf Ω).Raw) (x : Ω) : Flat (δ₊) E₀ :=
  blockScale (δ₊) • I.graphSection n s x

theorem normalizedGraph_hol {s : (HolSheaf Ω).Raw} (hi : x.val ∈ I.domain)
    (hs : (r.positiveLine h D ^ n).RegAt x s) (l : Flat (δ₊) E₀ →ₗ[ℂ] ℂ) :
    HolAt (fun z ↦ l (I.normalizedGraph n s z)) x := by
  simp only [normalizedGraph, map_smul, smul_eq_mul]
  exact regAt_const.mul (I.graphSection_hol n hi hs l)

theorem normalizedGraph_glue (hi : x.val ∈ I.domain) (hk : x.val ∈ K.domain)
    (s : (HolSheaf Ω).Raw) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap) (I.normalizedGraph n s x) =
      K.normalizedGraph n s x := by
  rw [normalizedGraph, normalizedGraph, map_smul, I.graphSection_glue K n hi hk]

theorem normalizedGraph_ne_iff (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    I.normalizedGraph n s x ≠ 0 ↔ vals s x ≠ 0 := by
  rw [normalizedGraph, smul_ne_zero_iff, and_iff_right (blockScale_ne_zero _),
    I.graphSection_ne_iff n hi]

theorem normalizedGraph_mem (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    I.normalizedGraph n s x ∈ TensorGrading.grade (ι₊) (I.patch.flag x.val).grade (p₊) := by
  have hq := I.positive_graphTensor_mem_grade n I.graphStepRanks_eq hi
  rw [I.mul_sum_stepDetWeight_eq_index n] at hq
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hq)

theorem normalizedGraph_hodge_sq (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    tensorHodgeNorm (I.patch.flag x.val) (I.normalizedGraph n s x) ^ 2 =
      ‖I.coefficient n s x‖ ^ 2 * I.positiveMetric x.val ^ n := by
  rw [normalizedGraph, graphSection, graphValue, smul_comm, tensorHodgeNorm_smul, mul_pow]
  exact congrArg (‖I.coefficient n s x‖ ^ 2 * ·) (graph_hodge_sq n I.graphStepRanks_eq (I.in_graph hi))

theorem normalizedGraph_hodge_eq (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    tensorHodgeNorm (I.patch.flag x.val) (I.normalizedGraph n s x) =
      tensorHodgeNorm (I.patch.flag x.val) (I.gradeSection n hi s) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (I.normalizedGraph_hodge_sq n hi s).trans (I.gradeSection_hodge_sq n hi s).symm

end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
