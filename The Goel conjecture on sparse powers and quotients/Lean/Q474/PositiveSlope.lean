import Q474.SupportHeight
import Q474.Threshold
import Mathlib.NumberTheory.Height.NumberField

open OAI.NumberTheory.Transcendence.Arith
namespace Q474
variable {K : Type*} [Field K] [NumberField K]

theorem positive_slope (u : K) (hu : Function.Injective (fun n : ℕ => u ^ n)) :
    0 < height u := by
  by_contra! h
  have hz := le_antisymm h (height_nonneg u)
  apply Set.infinite_range_of_injective hu
  refine (NumberField.finite_setOfPred_logHeight₁_le K 0).subset ?_
  rintro _ ⟨n,rfl⟩
  have he := height_pow u n
  rw [hz, mul_zero, height_eq] at he
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  exact le_of_eq ((div_eq_zero_iff.mp he).resolve_right hd)

/-- A quotient point whose height is bounded by the boundary count can
only occur in the explicit finite prefix. -/
theorem orbit_prefix {ι : Type*} [Finite ι] (x : ι → K) (i j : ι)
    (hj : x j ≠ 0) (u t : K) (ht : t ≠ 0) (m a b : ℕ)
    (he : x i / x j = (t ^ a / t ^ b) * u ^ m)
    (htime : height t ≤ Real.log m)
    (L C scale : ℝ) (hscale : 0 < scale) (hslope : 1 ≤ scale * height u)
    (logBound constBound : ℕ) (hl : scale * (L + (a : ℝ) + b) ≤ logBound)
    (hc : scale * C ≤ constBound)
    (hupper : projectiveHeight x ≤ L * Real.log m + C) :
    m ≤ cutoff logBound constBound := by
  by_contra! hn
  have h := scaled_cutoff logBound constBound m hn _ _ _ scale hscale hslope hl hc
  have hs := mixed_ratio_bound x i j hj u t ht m a b he
  have hmul := mul_le_mul_of_nonneg_left htime (show 0 ≤ (a : ℝ) + b by positivity)
  linarith only [h,hs,hmul,hupper]

end Q474
