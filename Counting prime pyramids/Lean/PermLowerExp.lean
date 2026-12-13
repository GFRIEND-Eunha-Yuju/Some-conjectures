import Mathlib

namespace Q404

theorem factorial_lower (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (n.factorial : ℝ) / (n : ℝ) ^ n := by
  rw [Real.exp_neg, ← inv_div]
  exact (inv_le_inv₀ (Real.exp_pos _) (by cases n <;> positivity)).mpr
    (Real.pow_div_factorial_le_exp n (Nat.cast_nonneg n) n)

end Q404

