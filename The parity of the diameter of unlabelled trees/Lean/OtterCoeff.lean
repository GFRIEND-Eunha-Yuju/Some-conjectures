import Mathlib

open PowerSeries

namespace Walsh.Otter

/-- Each fixed coefficient in the two tree series is a finite mixture, since
the decoration series has no constant term. -/
theorem mixture_coeff (R P T : PowerSeries ℝ) (hP0 : coeff 0 P = 0)
    (hsub : R = subst P T) (n : ℕ) :
    coeff n R = (∑ k ∈ Finset.range (n+1), coeff k T * coeff n (P^k)) ∧
    coeff n (R - C (1/2) * R^2) =
      (∑ k ∈ Finset.range (n+1), coeff k (T - C (1/2) * T^2) * coeff n (P^k)) := by
  rw [coeff_zero_eq_constantCoeff] at hP0
  have hp := HasSubst.of_constantCoeff_zero' hP0
  have hx := X_dvd_iff.mpr hP0
  have h (F : PowerSeries ℝ) :
      coeff n (subst P F) =
        ∑ k ∈ Finset.range (n+1), coeff k F * coeff n (P^k) := by
    rw [coeff_subst' hp]
    simp only [smul_eq_mul]
    refine finsum_eq_sum_of_support_subset _ ?_
    intro k hk
    by_contra hn
    apply hk
    have hkn : n < k := by
      change k ∉ Finset.range (n+1) at hn
      simp only [Finset.mem_range] at hn
      omega
    have hz : coeff n (P^k) = 0 := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx k) n hkn
    change coeff k F * coeff n (P^k) = 0
    rw [hz, mul_zero]
  rw [hsub]
  refine ⟨h T, ?_⟩
  rw [← h (T - C (1/2) * T^2), subst_sub hp, subst_mul hp, subst_C, subst_pow hp]
  rfl

end Walsh.Otter
