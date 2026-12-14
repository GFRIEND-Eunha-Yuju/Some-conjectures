import Mathlib

/-!
Section 4. A natural index contributes at most logarithmically to
the height of a polynomial evaluation. The height here is the sum
over all places, before division by the number field degree.
-/

namespace Q472.Arithmetic.Natural

/-- Estimate the height of an index by writing it as a sum of ones. -/
theorem nat_le {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    _root_.Height.logHeight₁ (n : K) ≤
      (_root_.Height.totalWeight K : ℝ) * Real.log ((n : ℝ) + 2) := by
  have bound : _root_.Height.logHeight₁ (n : K) ≤
      (_root_.Height.totalWeight K : ℝ) * Real.log (n : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul, _root_.Height.logHeight₁_one] using
      _root_.Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    rw [Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by norm_num)
  · exact Real.log_le_log (by exact_mod_cast hn) (le_add_of_nonneg_right (by norm_num))

/-- A linear bound for the logarithmic term when comparing two indices. -/
theorem log_linear (n : ℕ) :
    1 + Real.log ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) := by
  have estimate := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) + 2 by positivity)
  linarith only [estimate, show 0 ≤ (n : ℝ) by positivity]

end Q472.Arithmetic.Natural
