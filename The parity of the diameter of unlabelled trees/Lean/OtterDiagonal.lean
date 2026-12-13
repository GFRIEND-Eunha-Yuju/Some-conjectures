import Mathlib

open Filter Topology
namespace Walsh.Otter

theorem diagonal (r : ℕ → ℝ) (ρ : ℝ) (hr : ∀ n, 0 ≤ r n)
    (hρ : 0 < ρ) (h1 : ρ < 1) (hs : HasSum (fun n => r n * ρ^n) 1) :
    Tendsto (fun n : ℕ => (if Even n then r (n/2) else 0) * ρ^n * (n:ℝ)^(5/2:ℝ))
      atTop (𝓝 0) := by
  have hq : Real.sqrt ρ < 1 := by nlinarith [Real.sq_sqrt hρ.le]
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one 3 (Real.sqrt_nonneg ρ) hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg
      (mul_nonneg (by split; exact hr _; exact le_rfl) (by positivity)) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpow : (n:ℝ)^(5/2:ℝ) ≤ (n:ℝ)^3 :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (show (5/2:ℝ) ≤ 3 by norm_num)).trans_eq (by norm_num)
  rw [mul_comm _ ((n:ℝ)^(5/2:ℝ))]
  refine mul_le_mul hpow ?_ (mul_nonneg (by split; exact hr _; exact le_rfl) (by positivity)) (by positivity)
  split
  · next he =>
    obtain ⟨m,rfl⟩ := he
    have hu : r m * ρ^m ≤ 1 := by
      rw [← hs.tsum_eq]
      exact Summable.le_tsum hs.summable m (fun i _ => mul_nonneg (hr i) (pow_nonneg hρ.le i))
    rw [show (m+m)/2 = m by omega, pow_add, ← mul_assoc, ← two_mul, pow_mul, Real.sq_sqrt hρ.le]
    exact mul_le_of_le_one_left (by positivity) hu
  · simp only [zero_mul]; positivity

end Walsh.Otter

