import Mathlib

/-! Rational upper rounding for a degree-normalized dyadic logarithm. -/

namespace Q476.Algo.Absolute

private def logTwoUpper (m : ℕ) : ℚ :=
  (∑ i ∈ Finset.range m, (2 : ℚ)⁻¹ ^ (i + 1) / ((i : ℚ) + 1)) + (2 ^ m : ℚ)⁻¹

private theorem logTwoUpper_bounds (m : ℕ) :
    Real.log 2 ≤ (logTwoUpper m : ℝ) ∧
      (logTwoUpper m : ℝ) ≤ Real.log 2 + 2 * (2 ^ m : ℝ)⁻¹ := by
  have estimate := Real.abs_log_sub_add_sum_range_le
    (show |(2 : ℝ)⁻¹| < 1 by norm_num) m
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
    show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.log_inv, pow_succ (2 : ℝ)⁻¹ m,
    mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0), inv_pow (2 : ℝ) m] at estimate
  obtain ⟨lower, upper⟩ := abs_le.mp estimate
  simp only [logTwoUpper, Rat.cast_add, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
    Rat.cast_inv, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
  constructor <;> linarith only [lower, upper]

/-- The number of summands is the least m with 2^m ≥ 2n. -/
def rounded (n d : ℕ) : ℕ :=
  ⌈(n : ℚ) * logTwoUpper (Nat.clog 2 (2 * n)) / d⌉₊

private theorem ceil_bounds (q : ℚ) (hq : 0 ≤ (q : ℝ)) :
    (q : ℝ) ≤ (⌈q⌉₊ : ℝ) ∧ (⌈q⌉₊ : ℝ) ≤ (q : ℝ) + 1 := by
  refine ⟨Rat.cast_le_natCast.mpr (Nat.le_ceil q), ?_⟩
  have upper := (Nat.ceil_lt_add_one (Rat.cast_nonneg.mp hq)).le
  simpa only [Rat.cast_natCast, Rat.cast_add, Rat.cast_one] using
    (Rat.cast_le (K := ℝ)).mpr upper

theorem rounded_bounds (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) * Real.log 2 / d ≤ (rounded n d : ℝ) ∧
      (rounded n d : ℝ) ≤ (n : ℝ) * Real.log 2 / d + 2 := by
  let m := Nat.clog 2 (2 * n)
  have size : 2 * (n : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 * n)
  have error : 2 * (n : ℝ) * (2 ^ m : ℝ)⁻¹ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right size (by positivity : (0 : ℝ) ≤ (2 ^ m : ℝ)⁻¹)).trans ?_
    exact (mul_inv_cancel₀ (by positivity : (2 ^ m : ℝ) ≠ 0)).le
  obtain ⟨lower, upper⟩ := logTwoUpper_bounds m
  have degree : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have positive : (0 : ℝ) < d := zero_lt_one.trans_le degree
  have nonneg : 0 ≤ (logTwoUpper m : ℝ) :=
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans lower
  have hceil := ceil_bounds ((n : ℚ) * logTwoUpper m / d) (by
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) nonneg) positive.le)
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] at hceil
  constructor
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg n)) positive.le).trans hceil.1
  · refine hceil.2.trans ?_
    have scaled : (n : ℝ) * (logTwoUpper m : ℝ) / d ≤ (n : ℝ) * Real.log 2 / d + 1 := by
      rw [add_comm _ (1 : ℝ), ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ positive]
      linarith only [mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg n), error, degree]
    linarith only [scaled]

end Q476.Algo.Absolute
