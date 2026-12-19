import DengGraphHol
import DengWindowWeights

/-! # Positive graph steps and the Griffiths tensor order

A homogeneous vector of weight `p` occurs once in each of the steps `1, …, p`.
Count these occurrences in the actual filtration, including repeated steps but
excluding step zero. On a resolved chart the centre may be outside the open
sheet; compare its ranks with the effective grading via the connected marking.
-/
noncomputable section
open Module Filter Topology Q478.Hodge
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active
open HodgeAdapter PureFrameTate Deng.TensorBlocks

namespace Higgs.Plucker
section Grading
variable {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (A : HodgeGrading ℂ B)

/-- Retain the contribution from all pieces above a provisional cutoff. -/
private theorem sum_step_with_tail {k : ℤ} (hk : 0 ≤ k) :
    (∑ j ∈ Finset.Ioc 0 k, finrank ℂ (A.step j)) =
      (∑ p ∈ Finset.Ioc 0 k, p.toNat * finrank ℂ (A.piece p)) +
        k.toNat * finrank ℂ (A.step (k + 1)) := by
  induction k, hk using Int.leInduction with
  | base => simp
  | succ k hk ih =>
    have hs : Finset.Ioc 0 (k + 1) = insert (k + 1) (Finset.Ioc 0 k) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hn : k + 1 ∉ Finset.Ioc 0 k := by simp
    rw [hs, Finset.sum_insert hn, Finset.sum_insert hn, ih,
      show (k + 1).toNat = k.toNat + 1 by omega, WindowWeights.rank_step A (k + 1)]
    ring

/-- Degree zero contributes no weight, even when its piece is nonzero. -/
theorem sum_step_eq_weighted_piece {k : ℤ} (ht : A.step (k + 1) = ⊥) :
    (∑ j ∈ Finset.Ioc 0 k, finrank ℂ (A.step j)) =
      ∑ p ∈ Finset.Icc 0 k, p.toNat * finrank ℂ (A.piece p) := by
  rcases le_or_gt 0 k with hk | hk
  · rw [sum_step_with_tail A hk, ht, finrank_bot, Finset.Icc_eq_cons_Ioc hk, Finset.sum_cons]
    simp
  · rw [Finset.Ioc_eq_empty_of_le hk.le, Finset.Icc_eq_empty_of_lt hk, Finset.sum_empty,
      Finset.sum_empty]
end Grading

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} (Q : Flag M)

/-- The intrinsic grade rank is the jump of the actual flag. -/
theorem stepRank_eq_grade_add (p : ℤ) :
    stepRank Q p = finrank ℂ (Q.grade p) + stepRank Q (p + 1) := by
  have h := WindowWeights.rank_step (grading Q) p
  rw [grading_step] at h
  exact h

/-- No sharpness of `M.hi` and no strictness of the jumps are needed. -/
theorem sum_stepRank_eq_sum_grade :
    (∑ j ∈ Finset.Ioc 0 M.hi, stepRank Q j) =
      ∑ p ∈ Finset.Icc 0 M.hi, p.toNat * finrank ℂ (Q.grade p) := by
  have h := sum_step_eq_weighted_piece (grading Q) (k := M.hi) (by
    rw [grading_step]; exact Q.pos.bot)
  rw [grading_step] at h
  exact h

/-- Count the flattened slots themselves, not just the number of blocks. -/
theorem graphSizes_slots_card (n : ℕ) (s : Finset ℤ) (r : ℤ → ℕ) :
    Fintype.card (Slots (graphSizes n s r)) = n * ∑ j ∈ s, r j := by
  simp only [Slots, graphSizes, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_coe_sort]

/-- The tensor power for the positive steps has exactly the Griffiths order. -/
theorem graphSizes_slots_card_eq_order (n : ℕ) :
    Fintype.card (Slots (graphSizes n (Finset.Ioc 0 M.hi) (stepRank Q))) =
      Deng.GriffithsPower.order n (fun p : ↥(Finset.Icc 0 M.hi) ↦ p.val.toNat)
        (fun p ↦ finrank ℂ (Q.grade p.val)) := by
  rw [graphSizes_slots_card, sum_stepRank_eq_sum_grade, Deng.GriffithsPower.order]
  exact congrArg (n * ·) (Finset.sum_coe_sort _
    (fun p : ℤ ↦ p.toNat * finrank ℂ (Q.grade p))).symm

#print axioms sum_stepRank_eq_sum_grade
#print axioms graphSizes_slots_card_eq_order
end Higgs.Plucker

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Vojta.Geometry
open PathGeneration Higgs.Plucker
namespace SelectedFrame.Restriction
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
attribute [local instance] discreteGL discreteGL_spec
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

/-- The actual Tate shift supplies the vanishing at the upper endpoint. -/
theorem sum_effective_step_eq_sum_piece (h : PureFrameGrading.Compatible b G F.A F.q)
    (z : F.C.Z.TotalSpace) :
    (∑ j ∈ Finset.Ioc 0 (2 * width M), finrank ℂ ((effective F.C h z).step j)) =
      ∑ p ∈ Finset.Icc 0 (2 * width M), p.toNat * finrank ℂ ((effective F.C h z).piece p) :=
  sum_step_eq_weighted_piece _ (PureFrameTate.step_bounds F.C h z).2

namespace ResolvedPluckerChart
variable (I : r.ResolvedPluckerChart h D) (n : ℕ)
local notation "z₀" => r.representative I.y

/-- Compare the centre with the based frame via a point in the graph domain on
the open sheet. The marked point `I.x` need not lie in the graph domain. -/
theorem stepRank_effective (p : ℤ) :
    stepRank I.baseFlag p = finrank ℂ ((effective F.C h z₀).step p) := by
  obtain ⟨t, ht⟩ := meets (D := D) (p := I.center) (q := fun z ↦ z ∈ I.domain)
    (I.open_domain.eventually_mem I.mem_domain)
  let T := D.w.pt ⁻¹' I.W
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp I.connected
  have hw : Continuous (fun u : T ↦ D.w.pt u.val) :=
    (D.w.continuous_pt _).comp continuous_subtype_val
  have hf := I.patch.hol.continuousOn.comp_continuous hw (fun u ↦ u.property)
  have hc : IsLocallyConstant (fun z : T ↦ stepRank (I.patch.flag (D.w.pt z.val)) p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [(hf.continuousAt (x := z)).eventually
      (I.patch.flag (D.w.pt z.val)).hood_mem_nhds] with w hw
    exact stepRank_eq hw p
  refine (stepRank_eq (I.in_graph ht) p).symm.trans ?_
  refine (hc.apply_eq_of_preconnectedSpace ⟨t, ht.1⟩ ⟨I.x, I.hx⟩).trans ?_
  change stepRank (I.patch.flag (D.w.pt I.x)) p = _
  unfold stepRank
  rw [I.patch.filtration I.x I.hx, I.patch.based]
  exact (I.coord.ofSubmodule' _).finrank_eq

/-- The intrinsic grades at the extended centre have the original multiplicities. -/
theorem gradeRank_effective (p : ℤ) :
    finrank ℂ (I.baseFlag.grade p) = finrank ℂ ((effective F.C h z₀).piece p) := by
  have he := stepRank_eq_grade_add I.baseFlag p
  rw [I.stepRank_effective, I.stepRank_effective,
    WindowWeights.rank_step (effective F.C h z₀) p] at he
  exact (Nat.add_right_cancel he).symm

/-- Weighted rank identity in the exact interval used by the resolved graph. -/
theorem sum_stepRank_eq_sum_grade :
    (∑ j ∈ Finset.Ioc 0 (2 * width M), stepRank I.baseFlag j) =
      ∑ p ∈ Finset.Icc 0 (2 * width M), p.toNat * finrank ℂ (I.baseFlag.grade p) :=
  Higgs.Plucker.sum_stepRank_eq_sum_grade I.baseFlag

/-- Equivalently, both sums can be taken over just the positive labels. -/
theorem sum_stepRank_eq_sum_grade_Ioc :
    (∑ j ∈ Finset.Ioc 0 (2 * width M), stepRank I.baseFlag j) =
      ∑ p ∈ Finset.Ioc 0 (2 * width M), p.toNat * finrank ℂ (I.baseFlag.grade p) := by
  have hk : 0 ≤ 2 * width M := mul_nonneg (by decide) (width_nonneg M)
  rw [I.sum_stepRank_eq_sum_grade, Finset.Icc_eq_cons_Ioc hk, Finset.sum_cons]
  simp

/-- Also read the same sum on the effective centralizer, before the marking. -/
theorem sum_stepRank_eq_sum_effective :
    (∑ j ∈ Finset.Ioc 0 (2 * width M), stepRank I.baseFlag j) =
      ∑ p ∈ Finset.Icc 0 (2 * width M), p.toNat * finrank ℂ ((effective F.C h z₀).piece p) := by
  simp only [I.stepRank_effective]
  exact sum_effective_step_eq_sum_piece h z₀

/-- The graph tensor and the tensor of graded determinants use the same order. -/
theorem graphSizes_slots_card_eq_order :
    Fintype.card (Slots (graphSizes n (Finset.Ioc 0 (2 * width M)) (stepRank I.baseFlag))) =
      Deng.GriffithsPower.order n (fun p : ↥(Finset.Icc 0 (2 * width M)) ↦ p.val.toNat)
        (fun p ↦ finrank ℂ (I.baseFlag.grade p.val)) :=
  Higgs.Plucker.graphSizes_slots_card_eq_order I.baseFlag n

/-- Compute the order directly in the actual effective grading of the based frame. -/
theorem graphSizes_slots_card_eq_effective_order :
    Fintype.card (Slots (graphSizes n (Finset.Ioc 0 (2 * width M)) (stepRank I.baseFlag))) =
      Deng.GriffithsPower.order n (fun p : ↥(Finset.Icc 0 (2 * width M)) ↦ p.val.toNat)
        (fun p ↦ finrank ℂ ((effective F.C h z₀).piece p.val)) := by
  rw [I.graphSizes_slots_card_eq_order]
  simp only [I.gradeRank_effective]

/-- In particular, the two actual finite sets indexing the tensor factors are equinumerous. -/
theorem graphSizes_slots_card_eq_factors_card :
    Fintype.card (Slots (graphSizes n (Finset.Ioc 0 (2 * width M)) (stepRank I.baseFlag))) =
      Fintype.card (Deng.GriffithsPower.Factors n
        (fun p : ↥(Finset.Icc 0 (2 * width M)) ↦ p.val.toNat)
        (fun p ↦ finrank ℂ ((effective F.C h z₀).piece p.val))) := by
  rw [Deng.GriffithsPower.factors_card, I.graphSizes_slots_card_eq_effective_order]

#print axioms stepRank_effective
#print axioms gradeRank_effective
#print axioms sum_stepRank_eq_sum_grade
#print axioms sum_stepRank_eq_sum_grade_Ioc
#print axioms sum_stepRank_eq_sum_effective
#print axioms graphSizes_slots_card_eq_order
#print axioms graphSizes_slots_card_eq_effective_order
#print axioms graphSizes_slots_card_eq_factors_card
end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
