import Q472.Examples.Trace

/-!
The scalar equation in §6 over a characteristic-zero field. The formula for
the trace works in the field containing the unit before choosing an embedding.
-/

namespace Q472.Sharpness.Equation

open Q472.Examples.Trace

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem power_rec (x : K) (h : x ^ 2 + 1 = 3 * x) (k : ℕ) :
    x ^ (k + 2) + x ^ k = 3 * x ^ (k + 1) := by
  rw [pow_add, pow_succ x k]
  linear_combination x ^ k * h

theorem trace_formula (u : K) (hu : u ≠ 0) (hs : u + u⁻¹ = 3) (m : ℕ) :
    (traceSeq m : K) = u ^ m + (u⁻¹) ^ m := by
  have h : u ^ 2 + 1 = 3 * u := by
    linear_combination u * hs - mul_inv_cancel₀ hu
  have hi : (u⁻¹) ^ 2 + 1 = 3 * u⁻¹ := by
    linear_combination u⁻¹ * hs - mul_inv_cancel₀ hu
  have pair (k : ℕ) :
      (traceSeq k : K) = u ^ k + (u⁻¹) ^ k ∧
      (traceSeq (k + 1) : K) = u ^ (k + 1) + (u⁻¹) ^ (k + 1) := by
    induction k with
    | zero =>
      constructor
      · norm_num [trace_zero]
      · norm_num [trace_one, hs]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change (traceSeq (k + 2) : K) = u ^ (k + 2) + (u⁻¹) ^ (k + 2)
      have step : (traceSeq (k + 2) : K) + traceSeq k = 3 * (traceSeq (k + 1) : K) := by
        exact_mod_cast trace_add k
      rw [ih.1, ih.2] at step
      linear_combination step - power_rec u h k - power_rec u⁻¹ hi k
  exact (pair m).1

theorem solution (u : K) (hu : u ≠ 0) (hs : u + u⁻¹ = 3) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧
      (n : K) * 1 ^ n = (m : K) * u ^ m + (m : K) * (u⁻¹) ^ m := by
  refine ⟨m * traceSeq m, Nat.mul_pos hm (trace_pos m), ?_⟩
  rw [one_pow, mul_one, Nat.cast_mul, trace_formula u hu hs m, mul_add]

end Q472.Sharpness.Equation
