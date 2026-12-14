import Mathlib

/-!
# Distinct joint weights

The operators need not commute. This covers both conjugation on endomorphisms
and the distinct Frobenius conjugates of a character in Q473, Section 5.
-/

namespace Q473.GroupTheory

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (χ : κ → ι → K) (v : κ → V)
    (hχ : Function.Injective χ) (hv : ∀ j, v j ≠ 0)
    (heigen : ∀ i j, T i (v j) = χ j i • v j)

include hχ hv heigen

/-- Nonzero joint eigenvectors with distinct weights are linearly independent. -/
theorem linearIndependent_of_joint_eigenvectors : LinearIndependent K v := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro c hsum
    have hzero : ∀ j ∈ s, c j = 0 := by
      intro j hj
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (hχ.ne hja)
      -- Subtract the eigenvalue at a to eliminate that summand.
      have hshort : ∑ k ∈ s, (c k * (χ k i - χ a i)) • v k = 0 := by
        have h := congrArg (T i - χ a i • LinearMap.id : V →ₗ[K] V) hsum
        rw [map_sum, map_zero] at h
        simp only [map_smul] at h
        simpa only [LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, heigen, ← sub_smul, smul_smul,
          Finset.sum_insert ha, sub_self, mul_zero, zero_smul, zero_add] using h
      exact (mul_eq_zero.mp (ih (fun k => c k * (χ k i - χ a i)) hshort j hj)).resolve_right
        (sub_ne_zero.mpr hi)
    have hrest : ∑ j ∈ s, c j • v j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hzero j hj, zero_smul]
    rw [Finset.sum_insert ha, hrest, add_zero] at hsum
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (smul_eq_zero.mp hsum).resolve_right (hv _)
    · exact hzero j hj

/-- The number of distinct weights is bounded even for an arbitrary index type. -/
theorem cardinalMk_le_finrank_of_joint_eigenvectors [FiniteDimensional K V] :
    Cardinal.mk κ ≤ Module.finrank K V :=
  (linearIndependent_of_joint_eigenvectors T χ v hχ hv heigen).cardinalMk_le_finrank

/-- The natural-number bound for finite sets of weights. -/
theorem card_le_finrank_of_joint_eigenvectors [FiniteDimensional K V] [Fintype κ] :
    Fintype.card κ ≤ Module.finrank K V :=
  (linearIndependent_of_joint_eigenvectors T χ v hχ hv heigen).fintype_card_le_finrank

end Q473.GroupTheory
