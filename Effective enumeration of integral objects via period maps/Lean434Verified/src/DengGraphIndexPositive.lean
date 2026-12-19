import DengGraphDegreeModels

/-! # The starting index on a positive-dimensional period patch

A full-rank point for the actual effective flag exists on a quotient sheet.
At such a point a nontrivial lowering sees two consecutive nonempty grades.
Their ranks are intrinsic; no condition on a compactification is involved.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open ImmersedPolarized Q478.Twelve.PolarizedDifferential

private theorem adjacent_of_lowering {d : ℕ} {q : Cn d → Flag M} {t : Cn d}
    (hlo : M.lo = 0) (hd : 0 < d) (hi : Function.Injective (lowering q t)) :
    ∃ i ∈ Finset.Ioc 0 M.hi, 0 < finrank ℂ ((q t).grade i) ∧
      0 < finrank ℂ ((q t).grade (i-1)) := by
  let u : Cn d := fun _ ↦ 1
  have hu : u ≠ 0 := fun he ↦ one_ne_zero (congrFun he ⟨0,hd⟩)
  by_contra! hz
  apply hu
  apply hi
  rw [map_zero]
  apply LinearMap.ext
  intro v
  rw [LinearMap.zero_apply, ← (q t).sum_Q v, map_sum]
  apply Finset.sum_eq_zero
  intro i hst
  have hm := (q t).Q_mem i v
  have ht : lowering q t u ((q t).Q i v) ∈ (q t).grade (i-1) :=
    lowering_degree q t u i _ hm
  by_cases h : 0 < i
  · have he := (Finset.mem_Icc.mp hst).2
    by_cases hr : 0 < finrank ℂ ((q t).grade i)
    · have hb := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero
        (hz i (Finset.mem_Ioc.mpr ⟨h,he⟩) hr))
      rwa [hb,Submodule.mem_bot] at ht
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hr),Submodule.mem_bot] at hm
    rw [hm,map_zero]
  · let w := lowering q t u ((q t).Q i v)
    change w = 0
    rw [← (q t).sum_Q w]
    refine Finset.sum_eq_zero fun j hj ↦ (Q_on_grade (q t) j ht).trans (ite_eq_right ?_)
    have hlow := (Finset.mem_Icc.mp hj).1
    omega

local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)

/-- Comparison at an arbitrary point of any original quotient sheet. -/
theorem graphGradeRanks_at_sheet (D : F.Sheet P.wholeRefinement) {z : P.O.ratPt}
    (hz : z ∈ D.c.target) (i : ↥(S₊)) :
    r.graphGradeRanks h i = finrank ℂ ((D.flags h z).grade i.val) := by
  let U := (GriffithsPatch.cover F P.wholeRefinement h r.o).choose
  let T : F.GriffithsPatch P.wholeRefinement := ⟨D,⟨z,hz⟩⟩
  have hs (k : ℤ) : r.graphStepRanks h k = stepRank (D.flags h z) k := U.globalRanks T h k
  have e := r.graphRank_split h i
  rw [hs, hs, stepRank_eq_grade_add (D.flags h z) i.val] at e
  exact (Nat.add_right_cancel e).symm

/-- Positive grade and nonzero preceding grade on an actual immersive sheet. -/
theorem graphGradeRanks_adjacent :
    ∃ i : ↥(S₊), 0 < r.graphGradeRanks h i ∧
      r.graphStepRanks h i.val < r.graphStepRanks h (i.val-1) := by
  obtain ⟨A,-,ho⟩ := GriffithsPatch.cover F P.wholeRefinement h r.o
  obtain ⟨z,-,hz,hi⟩ := _root_.mem_closure_iff.mp
    ((A.D.graded_open_dense h).2 (A.in_sheet h ho)) Set.univ isOpen_univ (Set.mem_univ _)
  have hd : 0 < P.O.π.rdim z.val.support := by
    have hpos := P.pos
    rw [← P.O.π.rdim_eq_dim z.val.support] at hpos
    exact_mod_cast hpos
  obtain ⟨c,hc⟩ := P.O.π.hasDim_an z
  have ht := c.map_source hc
  have hm : c.symm (c z) ∈ A.D.c.target := by rwa [c.left_inv hc]
  have hh : Horizontal (fun w ↦ (A.D.flags h (c.symm w)).fil) (c z) :=
    ((A.D.variation h c).lifts (c z) ⟨ht,hm⟩).self_of_nhds.2.1
  have hj := (injective_differential_iff ht (A.D.hol_flags h hm) hh).mp
    (by rwa [c.left_inv hc])
  obtain ⟨i,hi',hp,hp'⟩ := adjacent_of_lowering rfl hd hj
  let y := c.symm (c z)
  let k : ↥(S₊) := ⟨i,hi'⟩
  let U := (GriffithsPatch.cover F P.wholeRefinement h r.o).choose
  let T : F.GriffithsPatch P.wholeRefinement := ⟨A.D,⟨y,hm⟩⟩
  have hs (j : ℤ) : r.graphStepRanks h j = stepRank (A.D.flags h y) j := U.globalRanks T h j
  refine ⟨k,by rw [r.graphGradeRanks_at_sheet h A.D hm k]; exact hp,?_⟩
  change r.graphStepRanks h i < r.graphStepRanks h (i-1)
  rw [hs,hs,stepRank_eq_grade_add _ (i-1),sub_add_cancel]
  exact Nat.lt_add_of_pos_left hp'

/-- The actual starting degree is at least the positive clearing exponent. -/
theorem graphP₀_ge (n : ℕ) : n ≤ r.graphP₀ h n := by
  obtain ⟨i,hp,-⟩ := r.graphGradeRanks_adjacent h
  have hv := (Finset.mem_Ioc.mp i.property).1
  have hw : 0 < GradeDet.weight (S₊) i := by unfold GradeDet.weight; omega
  apply Nat.le_mul_of_pos_right
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i,
    Nat.mul_pos (pow_pos hw _) hp⟩

end SelectedFrame.Restriction
end Positive.Active
end
