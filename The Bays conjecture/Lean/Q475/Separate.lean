import Mathlib

namespace Q475

/-- If no nonzero linear functional vanishes on the rows, their span contains
each coordinate vector. The row index type may be infinite. -/
theorem single_mem_span_of_sum_eq_zero {r : ℕ} {ι : Type*} (v : ι → Fin r → ℂ)
    (h : ∀ a : Fin r → ℂ, (∀ i, ∑ j, a j * v i j = 0) → ∀ j, a j = 0)
    (j : Fin r) :
    (Pi.single j 1 : Fin r → ℂ) ∈ Submodule.span ℂ (Set.range v) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  refine h (fun k => φ (Pi.single k 1)) ?_ j
  intro i
  have expand : (∑ k, v i k • (Pi.single k 1 : Fin r → ℂ)) = v i := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ∑ k, φ (Pi.single k 1) * v i k =
        φ (∑ k, v i k • (Pi.single k 1 : Fin r → ℂ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = 0 := by
      rw [expand]
      exact hφ (v i) (Submodule.subset_span (Set.mem_range_self i))

end Q475
