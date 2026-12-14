import Q472Search.Place
import Q472Search.Step
import Mathlib.Data.Finset.Preimage
import OAI.NumberTheory.EffectiveVojta.Transfer.StandardNumberField

namespace Q472Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private theorem hit_apply (x : K) (v : Place K) :
    Transfer.RealWorld.hit x v =
      if Transfer.RealWorld.logAbs x v = 0 then 0 else step v := rfl

/-- If a nonzero element is a unit outside a finite set of finite places,
its truncated mean charges each of these places at most once. -/
theorem mean_hit_le (x : Kˣ) (S : Finset (NumberField.FinitePlace K))
    (h : ∀ v : NumberField.FinitePlace K, v ∉ S → v (x : K) = 1) :
    Transfer.RealWorld.mean (Transfer.RealWorld.hit (x : K)) ≤
      ∑ v ∈ S, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ) /
        (Module.finrank ℚ K : ℝ) := by
  let s := S.preimage toFinite (toFinite_injective K).injOn
  have hsub : s.image toFinite ⊆ S := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_preimage.mp hw
  rw [Transfer.RealWorld.mean, finsum_eq_sum_of_support_subset _ (s := s.image Place.fin)]
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    rw [Finset.sum_image (fun _ _ _ _ => Place.fin.inj),
      Finset.sum_image (toFinite_injective K).injOn]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [toFinite_maximalIdeal, ← step_weight, hit_apply]
    apply mul_le_mul_of_nonneg_left _ (Place.weight_pos _).le
    split
    · exact step_nonneg _
    · exact le_rfl
  · intro v hv
    change v.weight * Transfer.RealWorld.hit (x : K) v ≠ 0 at hv
    cases v with
    | inf w =>
      exfalso
      apply hv
      rw [hit_apply, show step (Place.inf w) = 0 from rfl, ite_self, mul_zero]
    | fin w =>
      apply Finset.mem_image_of_mem
      apply Finset.mem_preimage.mpr
      by_contra hw
      apply hv
      rw [hit_zero_of_one w x (h _ hw), mul_zero]

end Q472Search
