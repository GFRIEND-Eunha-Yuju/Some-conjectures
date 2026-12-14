import Mathlib

/-!
Section 3. Once the height comparison provides an integer upper bound
for the coefficient of the logarithm, the remaining search is finite.
The input to `log_cutoff` is the numerical inequality obtained when two
distinct roots from one side occur in a minimal vanishing subsum.
-/

namespace Q472.Height.Cutoff

/-- Completing the square includes the cases where either input is zero. -/
theorem cutoff {N D : ℕ} (h : (N : ℝ) ≤ 4 * (D : ℝ) * Real.sqrt N) :
    N ≤ (4 * D) ^ 2 := by
  have bound : (N : ℝ) ≤ (4 * (D : ℝ)) ^ 2 := by
    nlinarith only [h, Real.sq_sqrt (Nat.cast_nonneg N),
      sq_nonneg (Real.sqrt N - 4 * (D : ℝ))]
  exact_mod_cast bound

/-- The logarithmic estimate already holds at index one. -/
theorem log_bound {N : ℕ} (hN : 1 ≤ N) :
    1 + Real.log ((N : ℝ) + 2) ≤ 4 * Real.sqrt N := by
  have lower : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have upper : Real.sqrt ((N : ℝ) + 2) ≤ 2 * Real.sqrt N := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    linarith only [lower]
  have positive : 0 < (N : ℝ) + 2 := by positivity
  have estimate := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr positive)
  rw [Real.log_sqrt positive.le] at estimate
  linarith only [estimate, upper]

/-- An explicit natural cutoff for the logarithmic height comparison. -/
theorem log_cutoff {N D : ℕ}
    (h : (N : ℝ) ≤ (D : ℝ) * (1 + Real.log ((N : ℝ) + 2))) :
    N ≤ (4 * D) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst N
    exact Nat.zero_le _
  apply cutoff
  calc
    (N : ℝ) ≤ (D : ℝ) * (1 + Real.log ((N : ℝ) + 2)) := h
    _ ≤ (D : ℝ) * (4 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left (log_bound (Nat.succ_le_of_lt hN)) (Nat.cast_nonneg D)
    _ = 4 * (D : ℝ) * Real.sqrt N := by ring

end Q472.Height.Cutoff
