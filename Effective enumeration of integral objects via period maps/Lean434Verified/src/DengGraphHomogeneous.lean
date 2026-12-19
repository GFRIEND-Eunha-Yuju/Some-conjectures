import DengGraphLeading

/-! # Total Hodge grade of the graph tensor

Each determinant block is homogeneous at the moving flag, even when its
columns are not. Flattening adds the weights of all blocks, including every
copy of a repeated step. We keep this weight as a sum over the steps.
-/
noncomputable section
open PiTensorProduct OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false

namespace Positive.Active
namespace Deng.TensorBlocks

/-- Flatten homogeneous rows into one homogeneous tensor. Expand the rows in
pure generators before concatenating their slot labels. -/
theorem flatten_tprod_mem_grade {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    {r : ι → ℕ} {A : ℤ → Submodule ℂ V} (k : ι → ℤ) (x : ∀ i, Row r V i)
    (hx : ∀ i, x i ∈ TensorGrading.grade (Fin (r i)) A (k i)) :
    (group r V).symm (tprod ℂ x) ∈ TensorGrading.grade (Slots r) A (∑ i, k i) := by
  classical
  unfold TensorGrading.grade at hx
  choose c t ht _ he using fun i ↦ Submodule.mem_span_iff_exists_finset_subset.mp (hx i)
  rw [← funext he, MultilinearMap.map_sum_finset, map_sum]
  refine Submodule.sum_mem _ fun y hy ↦ ?_
  rw [MultilinearMap.map_smul_univ, map_smul]
  refine Submodule.smul_mem _ _ ?_
  choose p v hp hv hvy using fun i ↦ ht i (Fintype.mem_piFinset.mp hy i)
  rw [← funext hvy, flatten_tprod]
  refine TensorGrading.tprod_mem_grade (Sigma.uncurry p) _ ?_ (fun a ↦ hv a.1 a.2)
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ hp i

end Deng.TensorBlocks

open Deng Deng.TensorBlocks
namespace Higgs.Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q : Flag M} (n : ℕ) (s : Finset ℤ) {r : ℤ → ℕ}

/-- The actual graph blocks use a common rank profile and its `finCongr` ordering. -/
theorem graphTensor_mem_grade_blocks (hb : ∀ j, r j = stepRank B j) (hq : Q ∈ B.hood) :
    graphTensor n s hb Q ∈ TensorGrading.grade (Slots (graphSizes n s r)) Q.grade
      (∑ a : Fin n × s, stepDetWeight B a.2) := by
  unfold graphTensor multiAlt
  refine flatten_tprod_mem_grade (fun a : Fin n × s ↦ stepDetWeight B a.2) _ ?_
  intro a
  rw [← stepDetWeight_eq hq a.2]
  exact altTensor_mem_stepDet_piece Q a.2 ((hb a.2).trans (stepRank_eq hq a.2).symm) _
    (fun i ↦ B.graph_mem Q a.2 _)

/-- Sum over steps with multiplicity `n`, using the ranks at the chart centre. -/
theorem graphTensor_mem_grade (hb : ∀ j, r j = stepRank B j) (hq : Q ∈ B.hood) :
    graphTensor n s hb Q ∈ TensorGrading.grade (Slots (graphSizes n s r)) Q.grade
      ((n : ℤ) * ∑ p ∈ s, stepDetWeight B p) := by
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_coe_sort] using graphTensor_mem_grade_blocks n s hb hq

/-- The same formula with both the grade and the weight evaluated at `Q`. -/
theorem graphTensor_mem_grade_at (hb : ∀ j, r j = stepRank B j) (hq : Q ∈ B.hood) :
    graphTensor n s hb Q ∈ TensorGrading.grade (Slots (graphSizes n s r)) Q.grade
      ((n : ℤ) * ∑ p ∈ s, stepDetWeight Q p) := by
  simpa only [stepDetWeight_eq hq] using graphTensor_mem_grade n s hb hq

end Higgs.Plucker

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry PathGeneration Higgs.Plucker PureFrameTate
namespace SelectedFrame.Restriction.ResolvedPluckerChart
open scoped TensorProduct
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {r : F.Restriction} {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} {h : PureFrameGrading.Compatible b G F.A F.q}
    {Y A : SchFT ℂ} {j : P.O ⟶ Y} {π : A ⟶ P.O} {m : ℕ}
    {D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m}

local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)

/-- All positive steps of the resolved chart, not just the strict jumps. -/
theorem positive_graphTensor_mem_grade (I : r.ResolvedPluckerChart h D) (n : ℕ)
    {d : ℤ → ℕ} (di : ∀ p, d p = stepRank I.baseFlag p) {x : D.Z.ratPt} (hx : x ∈ I.domain) :
    graphTensor n (S₊) di (I.patch.flag x) ∈
      TensorGrading.grade (Slots (graphSizes n (S₊) d)) (I.patch.flag x).grade
        ((n : ℤ) * ∑ p ∈ S₊, stepDetWeight I.baseFlag p) :=
  graphTensor_mem_grade n (S₊) di (I.in_graph hx)

end SelectedFrame.Restriction.ResolvedPluckerChart
end Positive.Active
end
