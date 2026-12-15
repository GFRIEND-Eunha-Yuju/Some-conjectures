import Mathlib

namespace Q478.Twelve

private theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have hs : (q : ℝ) ^ 2 = 2 := by exact_mod_cast h
  apply irrational_sqrt_two.ne_rat |q|
  rw [← hs, Real.sqrt_sq_eq_abs, Rat.cast_abs]

theorem square_unique (a b q : ℚ)
    (ha : a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2)
    (hb : b = 1 ∨ b = -1 ∨ b = 2 ∨ b = -2)
    (h : a = b*q^2) : a = b := by
  have htwo := rat_sq_ne_two q
  have hhalf : 2 * q ^ 2 ≠ 1 := by
    intro he
    apply rat_sq_ne_two (2 * q)
    rw [mul_pow]
    linarith
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | linarith [sq_nonneg q]
    | exact (htwo (by linarith)).elim
    | exact (hhalf (by linarith)).elim

end Q478.Twelve
