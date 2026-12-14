import Q472.Arithmetic.Natural

/-!
Explicit coefficient bound for the polynomial factors in §4.
All heights here use Mathlib's unnormalized weights. The sum inequality also
applies to the empty support, since the real logarithm at zero is zero.
-/

namespace Q472.Arithmetic.Poly

variable {K : Type*} [Field K] [NumberField K]

noncomputable def cost (p : Polynomial K) : ℝ :=
  (_root_.Height.totalWeight K : ℝ) * |Real.log (p.support.card : ℝ)| +
    ∑ k ∈ p.support, (|_root_.Height.logHeight₁ (p.coeff k)| +
      (k : ℝ) * (_root_.Height.totalWeight K : ℝ))

theorem cost_nonneg (p : Polynomial K) : 0 ≤ cost p := by
  unfold cost
  refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) ?_
  exact Finset.sum_nonneg fun k _ =>
    add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _))

theorem eval_le (p : Polynomial K) (n : ℕ) :
    _root_.Height.logHeight₁ (p.eval (n : K)) ≤
      cost p * (1 + Real.log ((n : ℝ) + 2)) := by
  have hlog : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hone : 1 ≤ 1 + Real.log ((n : ℝ) + 2) := le_add_of_nonneg_right hlog
  have hw : 0 ≤ (_root_.Height.totalWeight K : ℝ) := Nat.cast_nonneg _
  rw [Polynomial.eval_eq_sum]
  refine (_root_.Height.logHeight₁_sum_le p.support
    (fun k => p.coeff k * (n : K) ^ k)).trans ?_
  unfold cost
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ (Finset.sum_le_sum ?_)
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) hw).trans
      (le_mul_of_one_le_right (mul_nonneg hw (abs_nonneg _)) hone)
  · intro k _
    refine (_root_.Height.logHeight₁_mul_le (p.coeff k) ((n : K) ^ k)).trans ?_
    rw [_root_.Height.logHeight₁_pow, add_mul]
    refine add_le_add ((le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hone)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Natural.nat_le (K := K) n).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hw))
      (Nat.cast_nonneg k)

end Q472.Arithmetic.Poly
