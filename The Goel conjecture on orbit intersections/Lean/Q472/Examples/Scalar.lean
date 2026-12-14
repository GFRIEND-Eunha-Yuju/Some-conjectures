import Q472.Examples.Trace
import Q472.Examples.Algebra
import Q472.Examples.Nondeg

/-!
For §6, a fixed equation with three linear coefficients has nondegenerate
positive integral solutions with arbitrarily large logarithmic ratios.
For these quadratic units the passage from half the logarithm of the ratio
to absolute logarithmic height uses the two real embeddings, as in §6.
-/

namespace Q472.Examples.Scalar

noncomputable def unitRoot : ℝ := (3 + Real.sqrt 5) / 2

theorem unitRoot_gt_one : 1 < unitRoot := by
  unfold unitRoot
  linarith [Real.sqrt_nonneg 5]

theorem unitRoot_pos : 0 < unitRoot :=
  lt_trans zero_lt_one unitRoot_gt_one

theorem unitRoot_sum : unitRoot + unitRoot⁻¹ = 3 := by
  have h : unitRoot ^ 2 + 1 = 3 * unitRoot := by
    unfold unitRoot
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hu := unitRoot_pos.ne'
  field_simp
  nlinarith

theorem unitRoot_integral : IsIntegral ℤ unitRoot ∧ IsIntegral ℤ unitRoot⁻¹ :=
  Algebra.unit_integral unitRoot unitRoot_pos.ne' unitRoot_sum

theorem scalar_solution (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧
      (n : ℝ) * 1 ^ n = (m : ℝ) * unitRoot ^ m + (m : ℝ) * (unitRoot⁻¹) ^ m ∧
      Nondeg.NoProperZero ((n : ℝ) * 1 ^ n)
        (-(m * unitRoot ^ m)) (-(m * (unitRoot⁻¹) ^ m)) := by
  have hu := unitRoot_pos
  have htrace := Algebra.trace_formula Trace.traceSeq Trace.trace_zero Trace.trace_one
    Trace.trace_add unitRoot hu.ne' unitRoot_sum m
  have he : ((m * Trace.traceSeq m : ℕ) : ℝ) * 1 ^ (m * Trace.traceSeq m) =
      m * unitRoot ^ m + m * (unitRoot⁻¹) ^ m := by
    rw [one_pow, mul_one, Nat.cast_mul, htrace, mul_add]
  refine ⟨m * Trace.traceSeq m, Nat.mul_pos hm (Trace.trace_pos m), he, ?_⟩
  apply Nondeg.noProperZero_of_pos
  · positivity
  · positivity
  · exact he

theorem log_ratio (m : ℕ) (hm : 0 < m) :
    Real.log ((m * unitRoot ^ m) / (m * (unitRoot⁻¹) ^ m)) / 2 =
      (m : ℝ) * Real.log unitRoot := by
  have hu := unitRoot_pos
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hp := (pow_pos hu m).ne'
  have hi := (pow_pos (inv_pos.mpr hu) m).ne'
  rw [Real.log_div (mul_ne_zero hm' hp) (mul_ne_zero hm' hi),
    Real.log_mul hm' hp, Real.log_mul hm' hi,
    Real.log_pow, Real.log_pow, Real.log_inv]
  ring

/-- Every proposed bound on half the logarithm of the ratio is exceeded
by a nondegenerate solution of this single three-term equation. -/
theorem scalar_counterexample (B : ℝ) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      (n : ℝ) * 1 ^ n = (m : ℝ) * unitRoot ^ m + (m : ℝ) * (unitRoot⁻¹) ^ m ∧
      Nondeg.NoProperZero ((n : ℝ) * 1 ^ n)
        (-(m * unitRoot ^ m)) (-(m * (unitRoot⁻¹) ^ m)) ∧
      B < Real.log ((m * unitRoot ^ m) / (m * (unitRoot⁻¹) ^ m)) / 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (B / Real.log unitRoot))
  obtain ⟨hm0, hmb⟩ := max_lt_iff.mp hm
  have hm' : 0 < m := by exact_mod_cast hm0
  obtain ⟨n, hn, he, hnon⟩ := scalar_solution m hm'
  refine ⟨n, m, hn, hm', he, hnon, ?_⟩
  rw [log_ratio m hm']
  exact (div_lt_iff₀ (Real.log_pos unitRoot_gt_one)).mp hmb

end Q472.Examples.Scalar
