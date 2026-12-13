import ExDefs

open Polynomial MeasureTheory
namespace Q411
noncomputable section

theorem sob_comm (g h : ℝ) (p q : ℝ[X]) : sob g h p q = sob g h q p := by
  unfold sob
  simp only [mul_comm]

theorem sob_add_left (g h : ℝ) (p q r : ℝ[X]) :
    sob g h (p + q) r = sob g h p r + sob g h q r := by
  have i (s : ℝ[X]) : IntervalIntegrable (fun x => s.eval x * r.eval x) volume (-1 : ℝ) 1 :=
    (s.continuous.mul r.continuous).intervalIntegrable _ _
  unfold sob
  simp only [map_add, eval_add, add_mul]
  rw [intervalIntegral.integral_add (i p) (i q)]
  ring

theorem sob_add_right (g h : ℝ) (p q r : ℝ[X]) :
    sob g h p (q + r) = sob g h p q + sob g h p r := by
  rw [sob_comm, sob_add_left, sob_comm g h q, sob_comm g h r]

theorem sob_smul_left (g h c : ℝ) (p q : ℝ[X]) :
    sob g h (c • p) q = c * sob g h p q := by
  unfold sob
  simp only [map_smul, eval_smul, smul_eq_mul, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem sob_smul_right (g h c : ℝ) (p q : ℝ[X]) :
    sob g h p (c • q) = c * sob g h p q := by
  rw [sob_comm, sob_smul_left, sob_comm g h q]

private lemma der_neg (i : ℕ) :
    (derivative (X ^ i : ℝ[X])).eval (-1) = -(i : ℝ) * (-1) ^ i := by
  cases i with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow]
    simp [pow_succ]
    ring

private lemma der_one (i : ℕ) :
    (derivative (X ^ i : ℝ[X])).eval 1 = i := by
  simp [derivative_X_pow]

theorem sob_X_pow (g h : ℝ) (i j : ℕ) :
    sob g h (X ^ i) (X ^ j) =
      if Even (i+j) then 1 / ((i:ℝ) + j + 1) + 2 * g + 2 * i * j * h else 0 := by
  unfold sob
  rw [der_one, der_one, der_neg, der_neg]
  simp only [eval_pow, eval_X, one_pow]
  have e : -(i : ℝ) * (-1) ^ i * (-(j : ℝ) * (-1) ^ j) =
      (i : ℝ) * j * (-1) ^ (i+j) := by rw [pow_add]; ring
  rw [e]
  simp only [← pow_add]
  rw [integral_pow, pow_succ (-1 : ℝ), one_pow, Nat.cast_add]
  split_ifs with he
  · rw [he.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring

end
end Q411


