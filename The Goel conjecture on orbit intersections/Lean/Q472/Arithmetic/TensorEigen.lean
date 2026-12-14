import Mathlib

/-!
The rational matrix M ⊗ M − 1 has eigenvalue z * star z − 1 whenever M
has eigenvalue z. A diagonal coordinate witnesses nonvanishing.
-/

namespace Q472.Arithmetic.TensorEigen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrix (M : Matrix ι ι ℚ) : Matrix (ι × ι) (ι × ι) ℚ :=
  fun i j => M i.1 j.1 * M i.2 j.2 - (1 : Matrix (ι × ι) (ι × ι) ℚ) i j

theorem eigen (M : Matrix ι ι ℚ) (v : ι → ℂ) (z : ℂ) (hv : v ≠ 0)
    (he : ∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i) :
    ∃ w : ι × ι → ℂ, w ≠ 0 ∧
      ∀ i, (∑ j, (matrix M i j : ℂ) * w j) = (z * star z - 1) * w i := by
  have hconj (i : ι) :
      (∑ j, (M i j : ℂ) * star (v j)) = star z * star (v i) := by
    have hc := congrArg (starRingEnd ℂ) (he i)
    simp only [map_sum, map_mul, map_ratCast] at hc
    exact hc
  refine ⟨fun i => v i.1 * star (v i.2), ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    have hstar : star (v i) ≠ 0 := by
      intro h
      apply hi
      rw [← star_star (v i), h, star_zero]
    intro h
    exact (mul_ne_zero hi hstar) (congrFun h (i, i))
  · intro i
    have htensor :
        (∑ j : ι × ι, ((M i.1 j.1 * M i.2 j.2 : ℚ) : ℂ) * (v j.1 * star (v j.2))) =
          z * star z * (v i.1 * star (v i.2)) := by
      calc
        _ = (∑ j, (M i.1 j : ℂ) * v j) * (∑ k, (M i.2 k : ℂ) * star (v k)) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Rat.cast_mul]
          ring
        _ = _ := by
          rw [he, hconj]
          ring
    have hdiag :
        (∑ j : ι × ι, ((1 : Matrix (ι × ι) (ι × ι) ℚ) i j : ℂ) *
          (v j.1 * star (v j.2))) = v i.1 * star (v i.2) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · simp
    simp only [matrix, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [htensor, hdiag, one_mul]

end Q472.Arithmetic.TensorEigen
