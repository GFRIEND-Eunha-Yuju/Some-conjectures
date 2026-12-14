import Mathlib

/-!
The scalar example in §6 uses the trace of a power of a quadratic unit.
The only inputs for the trace formula are the two initial values, the
recurrence over natural numbers and the equation for the unit.
-/

namespace Q472.Examples.Algebra

theorem quadratic_pair (u : ℝ) (hu : u ≠ 0) (hs : u + u⁻¹ = 3) :
    u ^ 2 + 1 = 3 * u ∧ (u⁻¹) ^ 2 + 1 = 3 * u⁻¹ := by
  constructor
  · linear_combination u * hs - mul_inv_cancel₀ hu
  · linear_combination u⁻¹ * hs - mul_inv_cancel₀ hu

open Polynomial in
private theorem integral_of_quadratic (x : ℝ) (h : x ^ 2 + 1 = 3 * x) :
    IsIntegral ℤ x := by
  refine ⟨X ^ 2 + (C (-3 : ℤ) * X + 1), ?_, ?_⟩
  · apply monic_X_pow_add
    refine lt_of_le_of_lt (degree_add_le _ _) ?_
    rw [degree_C_mul_X (by norm_num : (-3 : ℤ) ≠ 0), degree_one]
    exact max_lt (WithBot.coe_lt_coe.2 (by decide : (1 : ℕ) < 2))
      (WithBot.coe_lt_coe.2 (by decide : (0 : ℕ) < 2))
  · change aeval x (X ^ 2 + (C (-3 : ℤ) * X + 1)) = 0
    simp only [map_add, map_pow, map_mul, aeval_X, aeval_C, map_one]
    norm_num
    linarith

theorem unit_integral (u : ℝ) (hu : u ≠ 0) (hs : u + u⁻¹ = 3) :
    IsIntegral ℤ u ∧ IsIntegral ℤ u⁻¹ := by
  obtain ⟨h, hi⟩ := quadratic_pair u hu hs
  exact ⟨integral_of_quadratic u h, integral_of_quadratic u⁻¹ hi⟩

private theorem power_rec (x : ℝ) (h : x ^ 2 + 1 = 3 * x) (k : ℕ) :
    x ^ (k + 2) + x ^ k = 3 * x ^ (k + 1) := by
  rw [pow_add, pow_succ x k]
  linear_combination x ^ k * h

theorem trace_formula (S : ℕ → ℕ) (h0 : S 0 = 2) (h1 : S 1 = 3)
    (hrec : ∀ m, S (m + 2) + S m = 3 * S (m + 1))
    (u : ℝ) (hu : u ≠ 0) (hs : u + u⁻¹ = 3) (m : ℕ) :
    (S m : ℝ) = u ^ m + (u⁻¹) ^ m := by
  obtain ⟨h, hi⟩ := quadratic_pair u hu hs
  have pair (k : ℕ) :
      (S k : ℝ) = u ^ k + (u⁻¹) ^ k ∧
      (S (k + 1) : ℝ) = u ^ (k + 1) + (u⁻¹) ^ (k + 1) := by
    induction k with
    | zero =>
      constructor
      · norm_num [h0]
      · norm_num [h1, hs]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change (S (k + 2) : ℝ) = u ^ (k + 2) + (u⁻¹) ^ (k + 2)
      have step : (S (k + 2) : ℝ) + S k = 3 * (S (k + 1) : ℝ) := by
        exact_mod_cast hrec k
      rw [ih.1, ih.2] at step
      linear_combination step - power_rec u h k - power_rec u⁻¹ hi k
  exact (pair m).1

end Q472.Examples.Algebra
