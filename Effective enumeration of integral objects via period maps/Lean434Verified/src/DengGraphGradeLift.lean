import DengTensorGradeLift
import DengGradeLiftDet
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
open Deng.TensorGrading
local notation "T₊" => Factors n (w₊) (u₊)

/-! # Holomorphic filtration representatives of the normalized graded section

The columns are lifted at the centre of the chart by the graphs of the
filtration steps. The correction determinant uses that same centre. On the
chart the pointwise projections yield precisely the section of the graded
bundle; the Hodge splitting itself is not used as a holomorphic splitting. -/

omit [IsOpenImmersion j.hom] in
def centralGradeFrames : Frames I.baseFlag (u₊) :=
  fun i ↦ finBasisOfFinrankEq ℂ _ (I.graphGradeRanks_eq i).symm

omit [IsOpenImmersion j.hom] in
def gradeColumns (p : D.Z.ratPt) : ∀ i : ↥(S₊), Fin ((u₊) i) → E₀ :=
  fun i ↦ liftColumn (I.centralGradeFrames i) (I.patch.flag p)

omit [IsOpenImmersion j.hom] in
theorem gradeColumns_mem (p : D.Z.ratPt) (i : ↥(S₊)) (j : Fin ((u₊) i)) :
    I.gradeColumns p i j ∈ (I.patch.flag p).fil i.val :=
  liftColumn_mem (I.centralGradeFrames i) _ j

omit [IsOpenImmersion j.hom] in
theorem gradeColumns_proj (hi : p ∈ I.domain) (i : ↥(S₊)) (j : Fin ((u₊) i)) :
    (I.patch.flag p).Q i.val (I.gradeColumns p i j) =
      ((liftFrames (I.in_graph hi) I.centralGradeFrames) i j : E₀) :=
  (liftGradeBasis_apply (I.in_graph hi) (I.centralGradeFrames i) j).symm

omit [IsOpenImmersion j.hom] in
theorem gradeColumns_hol (hi : p ∈ I.domain) (i : ↥(S₊)) (j : Fin ((u₊) i))
    (l : E₀ →ₗ[ℂ] ℂ) : HolAt (fun y ↦ l (I.gradeColumns y i j)) p :=
  (hol_liftColumn (I.in_graph hi) (I.centralGradeFrames i) j l).comp (I.patch.hol hi.1)

local notation "c₀" => (scale I.baseFlag.mem_hood I.graphStepRanks_eq I.centralGradeFrames (r.graphOrders h))⁻¹ ^ n

def gradeLift (s : (HolSheaf Ω).Raw) (x : Ω) : Flat (σ₊) E₀ :=
  blockScale (σ₊) • I.coefficient n s x • c₀ • liftVector n (I.gradeColumns x.val)

theorem gradeLift_hol {s : (HolSheaf Ω).Raw} (hi : x.val ∈ I.domain)
    (hs : (r.positiveLine h D ^ n).RegAt x s) (l : Flat (σ₊) E₀ →ₗ[ℂ] ℂ) :
    HolAt (fun y ↦ l (I.gradeLift n s y)) x := by
  simp only [gradeLift, map_smul, smul_eq_mul]
  refine regAt_const.mul ((I.coefficient_hol n hi hs).mul (regAt_const.mul ?_))
  exact (hol_liftVector n I.gradeColumns (I.gradeColumns_hol hi) l).comp regAt_subtype_val

theorem gradeLift_mem (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    I.gradeLift n s x ∈ (tensorHodgeGrading (T₊) (HodgeAdapter.grading (I.patch.flag x.val))).step (p₊) := by
  unfold gradeLift
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))
  exact liftVector_mem n (fun i ↦ (Finset.mem_Ioc.mp i.property).1.le)
    (liftFrames (I.in_graph hi) I.centralGradeFrames) (I.gradeColumns_mem x.val) (I.gradeColumns_proj hi)

theorem gradeLift_proj (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    (tensorHodgeGrading (T₊) (HodgeAdapter.grading (I.patch.flag x.val))).proj (p₊) (I.gradeLift n s x) =
      I.gradeSection n hi s := by
  rw [gradeLift, map_smul, map_smul, map_smul, gradeSection, gradeValue,
    corrected_eq_liftFrames n (I.in_graph hi) I.graphStepRanks_eq I.centralGradeFrames,
    liftVector_proj n (fun i ↦ (Finset.mem_Ioc.mp i.property).1.le)
      (liftFrames (I.in_graph hi) I.centralGradeFrames) (I.gradeColumns_mem x.val) (I.gradeColumns_proj hi)]

private theorem mul_sub_mem {E : Type} [AddCommGroup E] [Module ℂ E] {a b : E}
    {U : Submodule ℂ E} (z : ℂ) (h : a - b ∈ U) : z • a - z • b ∈ U := by
  rw [← smul_sub]; exact U.smul_mem _ h

theorem gradeLift_sub (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    I.gradeLift n s x - I.gradeSection n hi s ∈
      (tensorHodgeGrading (T₊) (HodgeAdapter.grading (I.patch.flag x.val))).step (((p₊) : ℤ) + 1) := by
  rw [gradeLift, gradeSection, gradeValue,
    corrected_eq_liftFrames n (I.in_graph hi) I.graphStepRanks_eq I.centralGradeFrames]
  refine mul_sub_mem _ (mul_sub_mem _ (mul_sub_mem _ ?_))
  exact liftVector_sub n (fun i ↦ (Finset.mem_Ioc.mp i.property).1.le)
    (liftFrames (I.in_graph hi) I.centralGradeFrames) (I.gradeColumns_mem x.val) (I.gradeColumns_proj hi)

end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
