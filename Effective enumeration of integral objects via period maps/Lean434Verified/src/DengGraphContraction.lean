import DengGraphGradeGlobal
import DengTensorFiltration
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
open Q478.Twelve.PolarizedDifferential Deng.TensorGrading

/-! # Bidegree and contraction of the normalized global section

Use the actual lowering of a flag pulled back to a parameter space. The
bound for this vector is P₀, not the full width of the tensor variation. -/

local notation "L₊" => order n (w₊) (u₊) * Int.toNat (2 * width M)
local notation "T₊" => Factors n (w₊) (u₊)

section Sizes
variable (r h)

theorem section_slots : Fintype.card (T₊) = order n (w₊) (u₊) := factors_card _ _ _

theorem section_indices : (p₊) + (∑ c : Copies n (w₊),
    sizeAt n (w₊) (u₊) c * (Int.toNat (2 * width M) - (w₊) c.1)) = L₊ := by
  have hw (i : ↥(S₊)) : (w₊) i ≤ Int.toNat (2 * width M) :=
    Int.toNat_le_toNat (Finset.mem_Ioc.mp i.property).2
  rw [coindex_eq n _ _ hw, Nat.add_sub_of_le (index_le n _ _ hw)]
end Sizes

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    (c : T → D.Z.ratPt) (t : T)

/-- The contracted value in an ordered list of directions. -/
def gradeContraction (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) (l : List T) : Flat (σ₊) E₀ :=
  (l.map (tensorHiggs (T₊) ∘ lowering (I.patch.flag ∘ c) t)).prod (I.gradeSection n hi s)

theorem gradeContraction_nil (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    I.gradeContraction n c t hi s [] = I.gradeSection n hi s := rfl

theorem gradeContraction_mem (hi : x.val ∈ I.domain) (e : c t = x.val)
    (s : (HolSheaf Ω).Raw) (l : List T) :
    I.gradeContraction n c t hi s l ∈ TensorGrading.grade (T₊) (I.patch.flag x.val).grade
      (((p₊) : ℤ) - l.length) := by
  have hd : ∀ θ ∈ l.map (lowering (I.patch.flag ∘ c) t), ∀ k,
      ∀ v ∈ (I.patch.flag x.val).grade k, θ v ∈ (I.patch.flag x.val).grade (k - 1) := by
    intro θ hθ k v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hθ
    rw [← e] at hv ⊢
    rw [lowering_on_grade (F := I.patch.flag ∘ c) (x := t) u hv]
    exact Subtype.property _
  have ht := tensorHiggs_prod_mem_grade _ hd (I.gradeSection_mem n hi s)
  rw [List.length_map, List.map_map] at ht
  exact ht

private theorem neg_grade {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {N : Model W} (Q : Flag N) (hN : N.lo = 0) (k : ℤ) (hk : k < 0) :
    Q.grade k = ⊥ := by
  by_contra hn
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  apply hne
  rw [← Q.sum_Q v]
  refine Finset.sum_eq_zero fun i hi ↦ (Q_on_grade Q i hv).trans (ite_eq_right ?_)
  have hlo := (Finset.mem_Icc.mp hi).1
  rw [hN] at hlo
  exact ne_of_gt (hk.trans_le hlo)

/-- Vanishing after P₀, including zero ranks and the empty tensor power. -/
theorem gradeContraction_zero (hi : x.val ∈ I.domain) (e : c t = x.val)
    (s : (HolSheaf Ω).Raw) (l : List T) (hl : (p₊) < l.length) :
    I.gradeContraction n c t hi s l = 0 := by
  have hm := I.gradeContraction_mem n c t hi e s l
  rwa [grade_eq_bot_of_neg (neg_grade _ rfl) (sub_neg.mpr (Int.ofNat_lt.mpr hl)),
    Submodule.mem_bot] at hm

end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
