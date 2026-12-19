import DengGraphGradeVector
import DengGraphGradeRank
import DengGraphHol
import DengPluckerLine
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
namespace Deng.HolCocycle
universe u
variable {Y : Type} [TopologicalSpace Y] [Plots Y] {ι : Type u} (C : HolCocycle Y ι)
  (n : ℕ) {i k : ι} {x : Y}

theorem power_ratio_trans (s : (HolSheaf Y).Raw) (hi : x ∈ C.domain i) (hk : x ∈ C.domain k) :
    vals s x / vals (C.frame i ^ n).val x * C.factor i k x ^ n =
      vals s x / vals (C.frame k ^ n).val x := by
  simp only [Units.val_pow_eq_pow_val, map_pow, Pi.pow_apply]
  rw [C.transition hi hk, mul_pow, mul_comm (C.factor i k x ^ n), ← div_div,
    div_mul_cancel₀ _ (pow_ne_zero n (C.ne i k x hi hk))]

end Deng.HolCocycle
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
variable (n : ℕ) {d : ℤ → ℕ} {u : ↥(Finset.Ioc (0 : ℤ) (2 * width M)) → ℕ}

/-! # Two realizations of the positive Griffiths line over the resolved charts

The holomorphic graph frame and the vector in the Hodge decomposition transform
by the same character. The second realization is fibrewise, not a claim that the
Hodge splitting is a holomorphic splitting of the ambient flat vector bundle. -/

omit [IsOpenImmersion j.hom] in
theorem graded_transport (hi : p ∈ I.domain) (hk : p ∈ K.domain)
    (di : ∀ i, d i = stepRank I.baseFlag i) (dk : ∀ i, d i = stepRank K.baseFlag i)
    (g : Frames (I.patch.flag p) u) (g' : Frames (K.patch.flag p) u) (o : Orders d u) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap)
      (corrected n (I.in_graph hi) di g o) =
      I.positiveFactor K p ^ n • corrected n (K.in_graph hk) dk g' o := by
  rw [corrected_transport n (I.ranks K hi hk) (I.preserves K hi.1 hk.1).1
    (I.preserves K hi.1 hk.1).2 (I.in_graph hi) (K.in_graph hk) di dk g g' o,
    I.positiveFactor_weighted K hi hk]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [quotientFactor, I.detProduct_eq K _ hi hk, I.detProduct_eq K _ hi hk,
    Finset.prod_singleton, Finset.prod_singleton]

omit [IsOpenImmersion j.hom] in
theorem positive_transport (hi : p ∈ I.domain) (hk : p ∈ K.domain)
    (di : ∀ i, d i = stepRank I.baseFlag i) (dk : ∀ i, d i = stepRank K.baseFlag i) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap)
      (graphTensor n (S₊) di (I.patch.flag p)) =
      I.positiveFactor K p ^ n • graphTensor n (S₊) dk (K.patch.flag p) := by
  rw [positiveFactor, I.detProduct_eq K _ hi hk]
  exact graphTensor_transport n _ di dk (I.preserves K hi.1 hk.1).1 (K.in_graph hk)

variable {x : {z : D.Z.ratPt // z.val.support ∉ D.boundary.divisor}}
local notation "C₊" => r.positiveCocycle h D

def coefficient (s : (HolSheaf Ω).Raw) (x : Ω) : ℂ :=
  vals s x / vals (((C₊).frame I) ^ n).val x

theorem coefficient_hol {s : (HolSheaf Ω).Raw} (hi : x.val ∈ I.domain)
    (hs : (r.positiveLine h D ^ n).RegAt x s) : HolAt (I.coefficient n s) x := by
  exact holAt_ratio hs (((C₊).regular (i := I) (x := x) hi).pow n)

theorem coefficient_trans (s : (HolSheaf Ω).Raw) (hi : x.val ∈ I.domain) (hk : x.val ∈ K.domain) :
    I.coefficient n s x * I.positiveFactor K x.val ^ n = K.coefficient n s x := by
  exact (C₊).power_ratio_trans n (x := x) (i := I) (k := K) s hi hk

/-- Read a regular section in the holomorphic graph realization. -/
def graphValue (di : ∀ i, d i = stepRank I.baseFlag i) (s : (HolSheaf Ω).Raw) (x : Ω) :
    Flat (graphSizes n (S₊) d) E₀ :=
  I.coefficient n s x • graphTensor n (S₊) di (I.patch.flag x.val)

theorem graphValue_hol (di : ∀ i, d i = stepRank I.baseFlag i) {s : (HolSheaf Ω).Raw}
    (hi : x.val ∈ I.domain) (hs : (r.positiveLine h D ^ n).RegAt x s)
    (l : Flat (graphSizes n (S₊) d) E₀ →ₗ[ℂ] ℂ) :
    HolAt (fun z ↦ l (I.graphValue n di s z)) x := by
  simp only [graphValue, map_smul, smul_eq_mul]
  exact (I.coefficient_hol n hi hs).mul ((I.hol_graphTensor n di
    (Finset.Ioc_subset_Icc_self.trans I.steps_eq.ge) l hi).comp regAt_subtype_val)

theorem graphValue_glue (hi : x.val ∈ I.domain) (hk : x.val ∈ K.domain)
    (di : ∀ i, d i = stepRank I.baseFlag i) (dk : ∀ i, d i = stepRank K.baseFlag i)
    (s : (HolSheaf Ω).Raw) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap) (I.graphValue n di s x) =
      K.graphValue n dk s x := by
  rw [graphValue, graphValue, map_smul, I.positive_transport K n hi hk di dk, smul_smul,
    I.coefficient_trans K n s hi hk]

/-- The fibrewise realization in the tensor product of the actual grades. -/
def gradeValue (hi : x.val ∈ I.domain) (di : ∀ i, d i = stepRank I.baseFlag i)
    (g : Frames (I.patch.flag x.val) u) (o : Orders d u) (s : (HolSheaf Ω).Raw) :
    Flat (sizeAt n (weight (S₊)) u) E₀ :=
  I.coefficient n s x • corrected n (I.in_graph hi) di g o

theorem gradeValue_glue (hi : x.val ∈ I.domain) (hk : x.val ∈ K.domain)
    (di : ∀ i, d i = stepRank I.baseFlag i) (dk : ∀ i, d i = stepRank K.baseFlag i)
    (g : Frames (I.patch.flag x.val) u) (g' : Frames (K.patch.flag x.val) u) (o : Orders d u)
    (s : (HolSheaf Ω).Raw) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap) (I.gradeValue n hi di g o s) =
      K.gradeValue n hk dk g' o s := by
  rw [gradeValue, gradeValue, map_smul, I.graded_transport K n hi hk di dk g g' o, smul_smul,
    I.coefficient_trans K n s hi hk]

theorem gradeValue_mem (hi : x.val ∈ I.domain) (di : ∀ i, d i = stepRank I.baseFlag i)
    (g : Frames (I.patch.flag x.val) u) (o : Orders d u) (s : (HolSheaf Ω).Raw) :
    I.gradeValue n hi di g o s ∈ TensorGrading.grade (Factors n (weight (S₊)) u)
      (I.patch.flag x.val).grade (index n (weight (S₊)) u) :=
  Submodule.smul_mem _ _ (corrected_mem n (fun i ↦ (Finset.mem_Ioc.mp i.property).1.le)
    (I.in_graph hi) di g o)

theorem gradeValue_ne_iff (hi : x.val ∈ I.domain) (di : ∀ i, d i = stepRank I.baseFlag i)
    (g : Frames (I.patch.flag x.val) u) (o : Orders d u) (s : (HolSheaf Ω).Raw) :
    I.gradeValue n hi di g o s ≠ 0 ↔ vals s x ≠ 0 := by
  simp only [gradeValue, ne_eq, smul_eq_zero, corrected_ne n (I.in_graph hi) di g o,
    or_false, coefficient, div_eq_zero_iff, vals_ne]

end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
