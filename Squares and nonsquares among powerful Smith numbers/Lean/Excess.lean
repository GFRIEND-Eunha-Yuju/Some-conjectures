import Moment

open Filter Topology

namespace Smith

/-- The positive excess over the linear digit-sum threshold. -/
noncomputable def excess (n : ℕ) : ℝ := max 0 ((S n : ℝ) - (4.5 + 1/20000 : ℝ) * (Nat.log 10 n : ℝ))

private theorem excess_bound_real (k x : ℝ) (hk : 200000 ≤ k) :
    max 0 (x - (4.5 + 1/20000 : ℝ) * k) ≤
      20000^3 / k^3 * (2*x-9*(k+1))^4 := by
  have kpos : 0 < k := by linarith
  apply max_le
  · positivity
  by_cases h : x - (4.5 + 1/20000 : ℝ) * k ≤ 0
  · exact h.trans (by positivity)
  have hpos : 0 ≤ 2*x-9*(k+1) := by linarith
  have hbound : k^3 ≤ (20000*(2*x-9*(k+1)))^3 :=
    pow_le_pow_left₀ kpos.le (by linarith) 3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2*x-9*(k+1)) * (20000*(2*x-9*(k+1)))^3 :=
      mul_le_mul (by linarith) hbound (by positivity) hpos
    _ = _ := by ring

private theorem excess_bound (k n : ℕ) (hk : 200000 ≤ k)
    (hn : n ∈ Finset.Ico (10^k) (10^(k+1))) :
    excess n / (n:ℝ) ≤
      (20000^3 / (k:ℝ)^3 / (10:ℝ)^k) * (2 * (S n : ℝ) - 9 * ((k+1 : ℕ) : ℝ)) ^ 4 := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
  have heq : Nat.log 10 n = k := Nat.log_eq_of_pow_le_of_lt_pow hl hu
  have hpow : (10:ℝ)^k ≤ (n:ℝ) := by exact_mod_cast hl
  unfold excess
  rw [heq, Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (excess_bound_real k (S n) (by exact_mod_cast hk))
    (by positivity) hpow

private theorem excess_bound_sum
    (k : ℕ) (hk : 200000 ≤ k) :
    (∑ n ∈ Finset.Ico (10^k) (10^(k+1)), excess n / (n : ℝ)) ≤
      (20000^3 * 10000 * 4 * 10 : ℝ) / (k : ℝ) := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have kp : 0 < (k : ℝ) := by linarith
  have sq : ((k : ℝ)+1)^2 ≤ 4 * (k : ℝ)^2 := by
    calc
      _ ≤ (2 * (k : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  calc
    _ ≤ ∑ n ∈ Finset.Ico (10^k) (10^(k+1)),
        (20000^3 / (k:ℝ)^3 / (10:ℝ)^k) * (2 * (S n : ℝ) - 9 * ((k+1 : ℕ) : ℝ)) ^ 4 :=
          Finset.sum_le_sum fun n hn => excess_bound k n hk hn
    _ ≤ (20000^3 / (k:ℝ)^3 / (10:ℝ)^k) * (10000 * ((k+1 : ℕ) : ℝ)^2 * (10:ℝ)^(k+1)) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (moment_four (k+1))
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun n hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
      · intro n _ _
        positivity
    _ ≤ (20000^3 / (k:ℝ)^3 / (10:ℝ)^k) * (10000 * (4 * (k : ℝ)^2) * (10:ℝ)^(k+1)) := by
      rw [Nat.cast_add, Nat.cast_one]
      gcongr
    _ = _ := by
      rw [pow_succ]
      field_simp
      ring

theorem excess_avg :
    Tendsto (fun k : ℕ => (∑ n ∈ Finset.Ico (10^k) (10^(k+1)), excess n / (n : ℝ)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (20000^3 * 10000 * 4 * 10 : ℝ) / (k : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun k => Finset.sum_nonneg fun n _ =>
      div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  · exact (eventually_ge_atTop 200000).mono fun k hk => excess_bound_sum k hk

end Smith
