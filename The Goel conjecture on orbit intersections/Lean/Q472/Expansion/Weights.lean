import Mathlib

/-!
Section 3. The binomial terms in a Jordan chain become polynomial
weights after extracting the common power of a nonzero eigenvalue.
The evaluation formulas include indices shorter than the chain.
-/

namespace Q472.Expansion.Weights

open Polynomial

/-- The falling factorial polynomial divided by the factorial and
by the corresponding power of the eigenvalue. -/
noncomputable def weight (a : ℂ) (j : ℕ) : Polynomial ℂ :=
  C ((j.factorial : ℂ)⁻¹) * descPochhammer ℂ j * C ((a ^ j)⁻¹)

@[simp] theorem weight_zero (a : ℂ) : weight a 0 = 1 := by
  simp [weight, descPochhammer_zero]

theorem eval_weight (a : ℂ) (j n : ℕ) :
    (weight a j).eval (n : ℂ) = (n.choose j : ℂ) * (a ^ j)⁻¹ := by
  have hf : (j.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero j
  simp only [weight, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]

theorem scaled_eval (a : ℂ) (ha : a ≠ 0) (j n : ℕ) :
    a ^ n * (weight a j).eval (n : ℂ) = (n.choose j : ℂ) * a ^ (n - j) := by
  rw [eval_weight]
  rcases le_or_gt j n with h | h
  · have hpow : a ^ n = a ^ (n - j) * a ^ j := by
      rw [← pow_add, Nat.sub_add_cancel h]
    calc
      _ = (n.choose j : ℂ) * a ^ (n - j) * (a ^ j * (a ^ j)⁻¹) := by
        rw [hpow]
        ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero j ha), mul_one]
  · simp [Nat.choose_eq_zero_of_lt h]

end Q472.Expansion.Weights
