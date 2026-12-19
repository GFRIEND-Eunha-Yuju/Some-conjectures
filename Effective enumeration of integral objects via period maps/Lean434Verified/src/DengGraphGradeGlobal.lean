import DengGraphGradeChart
import DengGraphGradeMetric
import DengGraphOrder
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

/-! # The positive section in the tensor representation on every sheet

The slot set, the Hodge index and all determinant orderings come from the
connected original quotient. They are independent of the sheet or chart.
The graph realization is holomorphic in flat coordinates. The grade
realization is defined in the Hodge splitting; it is not asserted to be
holomorphic in the same coordinates. -/

def graphSection (s : (HolSheaf Ω).Raw) (x : Ω) : Flat (graphSizes n (S₊) (d₊)) E₀ :=
  I.graphValue n I.graphStepRanks_eq s x

theorem graphSection_hol {s : (HolSheaf Ω).Raw} (hi : x.val ∈ I.domain)
    (hs : (r.positiveLine h D ^ n).RegAt x s)
    (l : Flat (graphSizes n (S₊) (d₊)) E₀ →ₗ[ℂ] ℂ) :
    HolAt (fun z ↦ l (I.graphSection n s z)) x :=
  I.graphValue_hol n I.graphStepRanks_eq hi hs l

theorem graphSection_glue (hi : x.val ∈ I.domain) (hk : x.val ∈ K.domain)
    (s : (HolSheaf Ω).Raw) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap) (I.graphSection n s x) =
      K.graphSection n s x :=
  I.graphValue_glue K n hi hk I.graphStepRanks_eq K.graphStepRanks_eq s

theorem graphSection_ne_iff (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    I.graphSection n s x ≠ 0 ↔ vals s x ≠ 0 := by
  simp only [graphSection, graphValue, ne_eq, smul_eq_zero,
    graphTensor_ne_zero n (S₊) I.graphStepRanks_eq (I.in_graph hi), or_false,
    coefficient, div_eq_zero_iff, vals_ne]

/-- Normalized for the alternating operators on every determinant block. -/
def gradeSection (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) : Flat (σ₊) E₀ :=
  blockScale (σ₊) • I.gradeValue n hi I.graphStepRanks_eq (I.graphGradeFrames hi) (r.graphOrders h) s

theorem gradeSection_glue (hi : x.val ∈ I.domain) (hk : x.val ∈ K.domain)
    (s : (HolSheaf Ω).Raw) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap) (I.gradeSection n hi s) =
      K.gradeSection n hk s := by
  rw [gradeSection, gradeSection, map_smul, I.gradeValue_glue K n hi hk
    I.graphStepRanks_eq K.graphStepRanks_eq (I.graphGradeFrames hi) (K.graphGradeFrames hk)
    (r.graphOrders h) s]

theorem gradeSection_mem (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    I.gradeSection n hi s ∈ TensorGrading.grade (Factors n (w₊) (u₊))
      (I.patch.flag x.val).grade (p₊) :=
  Submodule.smul_mem _ _ (I.gradeValue_mem n hi I.graphStepRanks_eq (I.graphGradeFrames hi)
    (r.graphOrders h) s)

theorem gradeSection_ne_iff (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    I.gradeSection n hi s ≠ 0 ↔ vals s x ≠ 0 := by
  rw [gradeSection, smul_ne_zero_iff, and_iff_right (blockScale_ne_zero _)]
  exact I.gradeValue_ne_iff n hi I.graphStepRanks_eq (I.graphGradeFrames hi) (r.graphOrders h) s

theorem gradeSection_hodge_sq (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    tensorHodgeNorm (I.patch.flag x.val) (I.gradeSection n hi s) ^ 2 =
      ‖I.coefficient n s x‖ ^ 2 * I.positiveMetric x.val ^ n :=
  corrected_hodge_mul n rfl rfl (mul_nonneg (by decide) (width_nonneg M)) (I.in_graph hi)
    I.graphStepRanks_eq (I.graphGradeFrames hi) (r.graphOrders h) (I.coefficient n s x)

end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
