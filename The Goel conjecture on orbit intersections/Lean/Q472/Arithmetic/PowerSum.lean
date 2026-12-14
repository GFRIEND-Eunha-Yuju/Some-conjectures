import Q472.Arithmetic.Polynomial

/-!
Section 4 of Q472. After applying a linear functional to one orbit, its
value is a finite sum of polynomial multiples of powers. The estimate uses
the number field height in Mathlib's normalization and allows an empty sum.
-/

namespace Q472.Arithmetic.PowerSum

open _root_.Height

variable {K I : Type*} [Field K] [NumberField K] [Fintype I]

noncomputable def cost (x : I → K) (p : I → Polynomial K) : ℝ :=
  |(totalWeight K : ℝ) * Real.log ((Finset.univ : Finset I).card : ℝ)| +
    ∑ i, (Poly.cost (p i) * 2 + logHeight₁ (x i))

theorem cost_nonneg (x : I → K) (p : I → Polynomial K) : 0 ≤ cost x p := by
  unfold cost
  refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => ?_)
  exact add_nonneg (mul_nonneg (Poly.cost_nonneg (p i)) (by norm_num))
    (zero_le_logHeight₁ (x i))

theorem sum_le (x : I → K) (p : I → Polynomial K) (n : ℕ) :
    logHeight₁ (∑ i, (p i).eval (n : K) * (x i) ^ n) ≤
      cost x p * ((n : ℝ) + 1) := by
  refine (logHeight₁_sum_le Finset.univ
    (fun i => (p i).eval (n : K) * (x i) ^ n)).trans ?_
  rw [cost, add_mul, Finset.sum_mul]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
      (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  · refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_pow, add_mul, mul_assoc (Poly.cost (p i))]
    refine add_le_add ((Poly.eval_le (p i) n).trans
      (mul_le_mul_of_nonneg_left (Natural.log_linear n) (Poly.cost_nonneg (p i)))) ?_
    rw [mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (zero_le_logHeight₁ (x i))

end Q472.Arithmetic.PowerSum
