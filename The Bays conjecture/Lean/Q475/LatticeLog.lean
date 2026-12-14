import Mathlib

namespace Q475

/-- A uniform polynomial height bound gives a logarithmic height bound. -/
theorem lattice_log_bound (K : ℝ) (hK : 1 ≤ K) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H x : ℝ, 0 ≤ H → x ≤ K * (2 + H)^d →
      Real.log (max 1 x) ≤ C * Real.log (2 + H) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := div_nonneg (Real.log_nonneg hK) h2.le
  refine ⟨Real.log K / Real.log 2 + d, add_nonneg hc (Nat.cast_nonneg d), ?_⟩
  intro H x hH hx
  have hp : 1 ≤ (2 + H)^d := one_le_pow₀ (by linarith : 1 ≤ 2 + H)
  have hmax : max 1 x ≤ K * (2 + H)^d :=
    max_le (one_le_mul_of_one_le_of_one_le hK hp) hx
  calc
    Real.log (max 1 x) ≤ Real.log (K * (2 + H)^d) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
    _ = Real.log K + d * Real.log (2 + H) := by
      rw [Real.log_mul (by linarith : K ≠ 0) (by linarith : (2 + H)^d ≠ 0), Real.log_pow]
    _ ≤ (Real.log K / Real.log 2 + d) * Real.log (2 + H) := by
      rw [add_mul]
      apply add_le_add_left
      exact (div_mul_cancel₀ (Real.log K) h2.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) hc)

end Q475
