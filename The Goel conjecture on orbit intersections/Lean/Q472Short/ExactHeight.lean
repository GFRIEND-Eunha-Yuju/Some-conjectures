import Q472.Sharpness.Unbounded
import Q472Short.Example

namespace Q472Short.ExactHeight
open Q472.Sharpness Q472.Sharpness.Quadratic Q472.Examples.Scalar NumberField

private theorem integral_contribution (x : K) (hx : IsIntegral ℤ x) (v : FinitePlace K) :
    Real.posLog (v x) = 0 := by
  apply (Real.posLog_eq_zero_iff _).mpr
  rw [← FinitePlace.norm_embedding_eq v, abs_of_nonneg (norm_nonneg _)]
  exact FinitePlace.norm_le_one K v.maximalIdeal (⟨x, hx⟩ : 𝓞 K)

private theorem at_infinity (v : InfinitePlace K) :
    Real.posLog (v u) + Real.posLog (v (u⁻¹)) = Real.log unitRoot := by
  have hs : v.embedding u + (v.embedding u)⁻¹ = 3 := by
    rw [← map_inv₀, ← map_add, unit_sum]
    rw [show (3 : K) = ((3 : ℕ) : K) by norm_num, map_natCast]
    norm_num
  have hr : (unitRoot : ℂ) + (unitRoot : ℂ)⁻¹ = 3 := by
    exact_mod_cast unitRoot_sum
  have hn : v.embedding u ≠ 0 := (map_ne_zero v.embedding).mpr unit_ne_zero
  have hnr : (unitRoot : ℂ) ≠ 0 := by exact_mod_cast unitRoot_pos.ne'
  have h : (v.embedding u - unitRoot) * (v.embedding u - (unitRoot : ℂ)⁻¹) = 0 := by
    calc
      _ = (v.embedding u) ^ 2 -
          ((unitRoot : ℂ) + (unitRoot : ℂ)⁻¹) * v.embedding u +
          (unitRoot : ℂ) * (unitRoot : ℂ)⁻¹ := by ring
      _ = 0 := by rw [hr, mul_inv_cancel₀ hnr, ← hs, add_mul, inv_mul_cancel₀ hn]; ring
  rw [← InfinitePlace.norm_embedding_eq v, ← InfinitePlace.norm_embedding_eq v,
    map_inv₀, norm_inv, ← Real.abs_log_eq_posLog_add_posLog_inv]
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, Complex.norm_of_nonneg unitRoot_pos.le,
      abs_of_pos (Real.log_pos unitRoot_gt_one)]
  · rw [sub_eq_zero.mp h, norm_inv, Complex.norm_of_nonneg unitRoot_pos.le,
      Real.log_inv, abs_neg, abs_of_pos (Real.log_pos unitRoot_gt_one)]

theorem twice_height :
    2 * Height.logHeight₁ u = (Module.finrank ℚ K : ℝ) * Real.log unitRoot := by
  rw [two_mul]
  nth_rw 2 [← Height.logHeight₁_inv u]
  rw [
    NumberField.logHeight₁_eq, NumberField.logHeight₁_eq]
  simp only [integral_contribution u unit_integral.1,
    integral_contribution u⁻¹ unit_integral.2, finsum_zero, add_zero]
  rw [← Finset.sum_add_distrib, ← NumberField.totalWeight_eq_finrank K,
    NumberField.totalWeight_eq_sum_mult K, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [← mul_add, at_infinity]

theorem exact_height (m : ℕ) :
    Height.logHeight₁ (u ^ (2*m)) / Module.finrank ℚ K = (m : ℝ) * Real.log unitRoot := by
  rw [Height.logHeight₁_pow, Nat.cast_mul, Nat.cast_ofNat,
    div_eq_iff (Projection.degree_pos K).ne']
  linear_combination (m : ℝ) * twice_height

end Q472Short.ExactHeight

#print axioms Q472Short.ExactHeight.exact_height
#print axioms Q472Short.Example.first_eq_scalar
#print axioms Q472Short.Example.disjoint_orbits
