import DengGraphLeading
import DengGraphOrder

/-! # The two Griffiths indices of the positive graph blocks

A vector of grade `p > 0` occurs in `p` steps, contributing `p` slots and
`p²` to the Hodge index per copy. Both formulas use the same positive labels
as `GradeDet.Orders`. They need no lower cutoff: steps of index at most zero
are never counted. In particular they apply to the effective window `[0, k]`.
-/
noncomputable section
open Module AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active
open Deng Deng.TensorBlocks

namespace Higgs.Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} (Q : Flag M) (n : ℕ)
local notation "s₊" => (Finset.Ioc 0 M.hi)

/-- Deleting label zero from the graded side does not change the slot count. -/
theorem graphSizes_slots_card_eq_order_Ioc :
    Fintype.card (Slots (graphSizes n s₊ (stepRank Q))) =
      GriffithsPower.order n (GradeDet.weight s₊) (fun i ↦ finrank ℂ (Q.grade i.val)) := by
  rw [graphSizes_slots_card, sum_stepRank_eq_sum_grade, GriffithsPower.order]
  refine congrArg (n * ·) ?_
  rw [Finset.sum_coe_sort s₊ (fun p : ℤ ↦ p.toNat * finrank ℂ (Q.grade p))]
  symm
  refine Finset.sum_subset Finset.Ioc_subset_Icc_self fun p hp hn ↦ ?_
  simp only [Finset.mem_Icc, Finset.mem_Ioc] at hp hn
  simp [show p = 0 by omega]

/-- Summation by parts with the term above the moving upper endpoint retained. -/
private theorem sum_Ioc_with_tail (f : ℤ → ℤ) {k : ℤ} (hk : 0 ≤ k) :
    (∑ p ∈ Finset.Ioc 0 k, f p) =
      (∑ p ∈ Finset.Ioc 0 k, p * (f p - f (p + 1))) + k * f (k + 1) := by
  induction k, hk using Int.leInduction with
  | base => simp
  | succ k hk ih =>
    have hs : Finset.Ioc 0 (k + 1) = insert (k + 1) (Finset.Ioc 0 k) :=
      (Finset.insert_Ioc_right_eq_Ioc_succ hk).symm
    have hn : k + 1 ∉ Finset.Ioc 0 k := by simp
    rw [hs, Finset.sum_insert hn, Finset.sum_insert hn, ih]
    ring

/-- The actual determinant weights count each grade with its squared label. -/
theorem sum_stepDetWeight_eq_sum_grade :
    (∑ p ∈ s₊, stepDetWeight Q p) = ∑ p ∈ s₊, p ^ 2 * (finrank ℂ (Q.grade p) : ℤ) := by
  rcases le_or_gt 0 M.hi with hk | hk
  · have ht : stepRank Q (M.hi + 1) = 0 := by rw [stepRank, Q.pos.bot, finrank_bot]
    have hw : stepDetWeight Q (M.hi + 1) = 0 := by simp [stepDetWeight, ht]
    rw [sum_Ioc_with_tail (stepDetWeight Q) hk, hw, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [pow_two, mul_assoc]
    apply congrArg (p * ·)
    rcases (Finset.mem_Ioc.mp hp).2.eq_or_lt with rfl | hlt
    · rw [hw, sub_zero, stepDetWeight, stepRank_eq_grade_add Q M.hi]
      simp [ht]
    · rw [stepDetWeight_split Q hlt, add_sub_cancel_right]
  · simp [Finset.Ioc_eq_empty_of_le hk.le]

/-- The weight of all `n` copies, in the integer indexing of the tensor grading. -/
theorem mul_sum_stepDetWeight_eq_index :
    (n : ℤ) * ∑ p ∈ s₊, stepDetWeight Q p =
      (GriffithsPower.index n (GradeDet.weight s₊) (fun i ↦ finrank ℂ (Q.grade i.val)) : ℤ) := by
  rw [sum_stepDetWeight_eq_sum_grade, GriffithsPower.index,
    Finset.sum_coe_sort s₊ (fun p : ℤ ↦ p.toNat ^ 2 * finrank ℂ (Q.grade p))]
  push_cast
  refine congrArg ((n : ℤ) * ·) (Finset.sum_congr rfl fun p hp ↦ ?_)
  rw [Int.toNat_of_nonneg (Finset.mem_Ioc.mp hp).1.le]

variable {k : ℤ} {d : ℤ → ℕ} {u : ↥(Finset.Ioc 0 k) → ℕ}

/-- Use the externally fixed block sizes and grade multiplicities without reindexing. -/
theorem graphSizes_slots_card_eq_order_of_ranks (hhi : M.hi = k)
    (hd : ∀ p, d p = stepRank Q p) (hu : ∀ i, u i = finrank ℂ (Q.grade i.val)) :
    Fintype.card (Slots (graphSizes n (Finset.Ioc 0 k) d)) =
      GriffithsPower.order n (GradeDet.weight (Finset.Ioc 0 k)) u := by
  subst k
  rw [funext hd, funext hu]
  exact graphSizes_slots_card_eq_order_Ioc Q n

/-- The index needs only the grade ranks, not a separate choice of step ranks. -/
theorem mul_sum_stepDetWeight_eq_index_of_ranks (hhi : M.hi = k)
    (hu : ∀ i, u i = finrank ℂ (Q.grade i.val)) :
    (n : ℤ) * ∑ p ∈ Finset.Ioc 0 k, stepDetWeight Q p =
      (GriffithsPower.index n (GradeDet.weight (Finset.Ioc 0 k)) u : ℤ) := by
  subst k
  rw [funext hu]
  exact mul_sum_stepDetWeight_eq_index Q n

#print axioms graphSizes_slots_card_eq_order_Ioc
#print axioms sum_stepDetWeight_eq_sum_grade
#print axioms mul_sum_stepDetWeight_eq_index
#print axioms graphSizes_slots_card_eq_order_of_ranks
#print axioms mul_sum_stepDetWeight_eq_index_of_ranks
end Higgs.Plucker

namespace SelectedFrame.Restriction
open PathGeneration Higgs.Plucker PureFrameTate
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V}
    (r : F.Restriction) (h : PureFrameGrading.Compatible b G F.A F.q) (n : ℕ)
local notation "s₊" => (Finset.Ioc 0 (2 * width M))

/-- The two global slot sets have the same size, before choosing a sheet or chart. -/
theorem graphSizes_slots_card_eq_global_order :
    Fintype.card (Slots (graphSizes n s₊ (r.graphStepRanks h))) =
      GriffithsPower.order n (GradeDet.weight s₊) (r.graphGradeRanks h) := by
  let U := (GriffithsPatch.cover F P.wholeRefinement h r.o).choose
  exact graphSizes_slots_card_eq_order_Ioc (U.D.flags h U.o.val) n

/-- The determinant-weight formula expressed entirely in the global rank functions. -/
theorem graphStepRanks_weight_eq_index :
    (n : ℤ) * ∑ p ∈ s₊, (p * (r.graphStepRanks h p : ℤ) +
        ∑ j ∈ Finset.Ioc p (2 * width M), (r.graphStepRanks h j : ℤ)) =
      (GriffithsPower.index n (GradeDet.weight s₊) (r.graphGradeRanks h) : ℤ) := by
  let U := (GriffithsPatch.cover F P.wholeRefinement h r.o).choose
  exact mul_sum_stepDetWeight_eq_index (U.D.flags h U.o.val) n

namespace ResolvedPluckerChart
variable {r h} {Y A : SchFT ℂ} {j : P.O ⟶ Y} {π : A ⟶ P.O} {m : ℕ}
    {D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m}
    (I : r.ResolvedPluckerChart h D) {p : D.Z.ratPt}

/-- The weights computed at any graph centre give the global Griffiths index. -/
theorem mul_sum_stepDetWeight_eq_index :
    (n : ℤ) * ∑ j ∈ s₊, stepDetWeight I.baseFlag j =
      (GriffithsPower.index n (GradeDet.weight s₊) (r.graphGradeRanks h) : ℤ) :=
  mul_sum_stepDetWeight_eq_index_of_ranks I.baseFlag n rfl I.graphGradeRanks_eq

/-- The same identity holds on the whole marked patch, even outside `I.domain`. -/
theorem mul_sum_stepDetWeight_eq_index_at (hp : p ∈ I.W) :
    (n : ℤ) * ∑ j ∈ s₊, stepDetWeight (I.patch.flag p) j =
      (GriffithsPower.index n (GradeDet.weight s₊) (r.graphGradeRanks h) : ℤ) :=
  mul_sum_stepDetWeight_eq_index_of_ranks (I.patch.flag p) n rfl (I.graphGradeRanks_at hp)

#print axioms graphSizes_slots_card_eq_global_order
#print axioms graphStepRanks_weight_eq_index
#print axioms mul_sum_stepDetWeight_eq_index
#print axioms mul_sum_stepDetWeight_eq_index_at
end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
