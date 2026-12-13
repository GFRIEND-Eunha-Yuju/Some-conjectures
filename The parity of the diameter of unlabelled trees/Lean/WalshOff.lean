import WalshSplit
namespace Walsh
open Finset

/-- Split the cost of the long decorations by the size of the retained tree. -/
theorem off_cost (ρ : ℝ) (r u : ℕ → ℝ) (t : ℕ → ℕ → ℝ) (n : ℕ)
    (hρ : 0 < ρ) (hr : ∀ k, 0 ≤ r k) (ht : ∀ m, t n m ≤ u m) :
    (n : ℝ) ^ (5/2 : ℝ) * ρ ^ n * (∑ k ∈ (range (n+1)).filter (fun k => n < 2*k), r k * t n (n-k)) ≤
      largeSum (fun k => r k * ρ^k) (fun m => u m * ρ^m) n +
      smallSum (fun k => r k * ρ^k) (fun j m => t j m * ρ^m) n := by
  unfold largeSum smallSum
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have eq (x : ℝ) :
      (n:ℝ)^(5/2:ℝ) * (r k * ρ^k * (x * ρ^(n-k))) =
      (n:ℝ)^(5/2:ℝ) * ρ^n * (r k * x) := by
    calc
      _ = (n:ℝ)^(5/2:ℝ) * (ρ^k * ρ^(n-k)) * (r k * x) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hn : 0 ≤ (n:ℝ)^(5/2:ℝ) * ρ^n := by positivity
  by_cases hk' : 2*k ≤ n
  · simp [not_lt.mpr hk']
  · have hg := lt_of_not_ge hk'
    by_cases hm : (n:ℝ)^(3/4:ℝ) ≤ ((n-k:ℕ):ℝ)
    · simp only [hk', hg, hm, not_lt.mpr hm, false_and, and_self, true_and,
        if_true, if_false, mul_zero, zero_add, add_zero, eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ht _) (hr _)) hn
    · simp only [hk', hg, hm, lt_of_not_ge hm, false_and, and_self, true_and,
        if_true, if_false, mul_zero, zero_add, add_zero, eq, le_refl]

end Walsh
