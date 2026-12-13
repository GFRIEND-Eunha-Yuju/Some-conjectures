import Mathlib
open Filter Topology Finset
namespace Walsh

noncomputable def normCount (ρ : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (5/2 : ℝ) * ρ ^ n * a n

noncomputable def mainSum (ρ : ℝ) (r b : ℕ → ℝ) (K H : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (5/2 : ℝ) * ρ ^ n *
    ∑ k ∈ (range (n+1)).filter (fun k => 2*k ≤ n ∧ K k ≤ H n), r k * b (n-k)

noncomputable def largeSum (R U : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^(5/2:ℝ) * ∑ k ∈ (Finset.range (n+1)).filter
    (fun k => n < 2*k ∧ (n:ℝ)^(3/4:ℝ) ≤ ((n-k:ℕ):ℝ)), R k * U (n-k)

noncomputable def smallSum (R : ℕ → ℝ) (T : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^(5/2:ℝ) * ∑ k ∈ (Finset.range (n+1)).filter
    (fun k => n < 2*k ∧ ((n-k:ℕ):ℝ) < (n:ℝ)^(3/4:ℝ)), R k * T n (n-k)

/-- Split the cost of the long decorations by the size of the retained tree. -/
theorem split_cost (ρ : ℝ) (r b u : ℕ → ℝ) (t : ℕ → ℕ → ℝ) (n : ℕ)
    (hρ : 0 < ρ) (hr : ∀ k, 0 ≤ r k) (ht : ∀ m, t n m ≤ b m)
    (hb : ∀ m, b m ≤ u m) :
    (n : ℝ) ^ (5/2 : ℝ) * ρ ^ n * (∑ k ∈ range (n+1), r k * t n (n-k)) ≤
      mainSum ρ r b (fun _ => 0) (fun _ => 0) n +
      largeSum (fun k => r k * ρ^k) (fun m => u m * ρ^m) n +
      smallSum (fun k => r k * ρ^k) (fun j m => t j m * ρ^m) n := by
  unfold mainSum largeSum smallSum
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
  · simp only [hk', le_refl, and_self, if_true, not_lt.mpr hk', false_and, if_false,
      mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht _) (hr _)) hn
  · have hg := lt_of_not_ge hk'
    by_cases hm : (n:ℝ)^(3/4:ℝ) ≤ ((n-k:ℕ):ℝ)
    · simp only [hk', hg, hm, not_lt.mpr hm, false_and, and_self, true_and,
        if_true, if_false, mul_zero, zero_add, add_zero, eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((ht _).trans (hb _)) (hr _)) hn
    · simp only [hk', hg, hm, lt_of_not_ge hm, false_and, and_self, true_and,
        if_true, if_false, mul_zero, zero_add, add_zero, eq, le_refl]

theorem weighted_bound (f : ℕ → ℝ) (a : ℝ) (hf : Tendsto f atTop (𝓝 a)) :
    ∃ B : ℝ, ∀ n, |f n| ≤ B := by
  obtain ⟨B,h⟩ := hf.abs.bddAbove_range
  exact ⟨B,fun n => h ⟨n,rfl⟩⟩
end Walsh
