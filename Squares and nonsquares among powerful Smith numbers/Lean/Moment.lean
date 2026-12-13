import Digits

namespace Smith

open Finset

private lemma decimal_blocks (m : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ range (m * 10), f a) =
      ∑ n ∈ range m, ∑ r ∈ range 10, f (n * 10 + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ _ m, ih]

private lemma next_digit (n r k : ℕ) (hr : r < 10) :
    2 * (S (n * 10 + r) : ℝ) - 9 * ((k+1 : ℕ) : ℝ) =
      (2 * (S n : ℝ) - 9 * (k : ℝ)) + (2 * (r : ℝ) - 9) := by
  rw [S_rec (n * 10 + r), show (n * 10 + r) % 10 = r by omega,
      show (n * 10 + r) / 10 = n by omega]
  push_cast
  ring

private lemma digit_two (x : ℝ) :
    (∑ r ∈ range 10, (x + (2 * (r : ℝ) - 9)) ^ 2) = 10 * x^2 + 330 := by
  norm_num [sum_range_succ]
  ring

private lemma digit_four (x : ℝ) :
    (∑ r ∈ range 10, (x + (2 * (r : ℝ) - 9)) ^ 4) =
      10 * x^4 + 1980 * x^2 + 19338 := by
  norm_num [sum_range_succ]
  ring

private lemma moment_step (k d : ℕ) :
    (∑ n ∈ range (10^(k+1)), (2 * (S n : ℝ) - 9 * ((k+1 : ℕ) : ℝ)) ^ d) =
      ∑ n ∈ range (10^k), ∑ r ∈ range 10,
        ((2 * (S n : ℝ) - 9 * (k : ℝ)) + (2 * (r : ℝ) - 9)) ^ d := by
  rw [pow_succ, decimal_blocks]
  refine sum_congr rfl (fun n _ => sum_congr rfl (fun r hr => ?_))
  rw [next_digit n r k (mem_range.mp hr)]

private theorem moment_two (k : ℕ) :
    (∑ n ∈ range (10^k), (2 * (S n : ℝ) - 9 * (k : ℝ)) ^ 2) =
      33 * (k : ℝ) * (10 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [moment_step]
    simp only [digit_two, sum_add_distrib, ← mul_sum, ih, sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [pow_succ (10 : ℝ) k]
    ring

/-- Fourth moment for twice the centred decimal digit sum. -/
theorem moment_four (k : ℕ) :
    (∑ n ∈ range (10^k), (2 * (S n : ℝ) - 9 * (k : ℝ)) ^ 4) ≤
      10000 * (k : ℝ)^2 * (10 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [moment_step]
    simp only [digit_four, sum_add_distrib, ← mul_sum, moment_two, sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    rw [pow_succ (10 : ℝ) k]
    have h : 0 ≤ (k : ℝ) * (10 : ℝ)^k := by positivity
    have h' : 0 ≤ (10 : ℝ)^k := by positivity
    linarith only [ih, h, h']

end Smith
