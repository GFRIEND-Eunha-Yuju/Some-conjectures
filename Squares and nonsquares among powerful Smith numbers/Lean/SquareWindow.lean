import Digits

namespace Smith
open Filter Topology

def smallDigits (r k : ℕ) : Finset ℕ :=
  (Finset.range (10^(r*k))).filter fun n => 2*S n + k < 9*(r*k)

theorem smallDigits_limit
    (moment : ∀ t : ℕ, (∑ n ∈ Finset.range (10^t), (2 * (S n : ℝ) - 9 * (t : ℝ)) ^ 4)
      ≤ 10000 * (t : ℝ)^2 * (10:ℝ)^t)
    (r : ℕ) :
    Tendsto (fun k : ℕ => ((smallDigits r k).card : ℝ) / ((10 ^ (r*k) : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ => 10000 * (r : ℝ)^2 * (1 / (k : ℝ))^2)
      atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := 10000 * (r : ℝ)^2)).mul
      (tendsto_one_div_atTop_nhds_zero_nat.pow 2)
    rw [show (0:ℝ)^2 = 0 by norm_num, mul_zero] at ht
    exact ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hbound : ((smallDigits r k).card : ℝ) * (k : ℝ)^4 ≤
      10000 * ((r*k : ℕ) : ℝ)^2 * (10:ℝ)^(r*k) := by
    calc
      _ = ∑ _n ∈ smallDigits r k, (k : ℝ)^4 := by simp
      _ ≤ ∑ n ∈ smallDigits r k, (2 * (S n : ℝ) - 9 * ((r*k : ℕ) : ℝ))^4 := by
        apply Finset.sum_le_sum
        intro n hn
        have h : 2 * (S n : ℝ) + k < 9 * ((r*k : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hn).2
        rw [← neg_sub (9 * ((r*k : ℕ) : ℝ)) (2 * (S n : ℝ)), show (-(9 * ((r*k : ℕ) : ℝ) - 2 * (S n : ℝ))) ^ 4 = (9 * ((r*k : ℕ) : ℝ) - 2 * (S n : ℝ)) ^ 4 by ring]
        exact pow_le_pow_left₀ hkp.le (by linarith) 4
      _ ≤ ∑ n ∈ Finset.range (10^(r*k)),
          (2 * (S n : ℝ) - 9 * ((r*k : ℕ) : ℝ))^4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ ≤ _ := moment (r*k)
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_mul] at hbound
  rw [div_le_iff₀ (by positivity), div_pow, one_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<(k:ℝ)^2 by positivity)
  linarith

theorem S_split (a k : ℕ) : S a = S (a / 10^k) + S (a % 10^k) := by
  have h := S_append (a := a / 10^k) (Nat.mod_lt a (by positivity : 0 < 10^k))
  rwa [Nat.mul_comm, Nat.div_add_mod] at h

theorem S_three_windows (a k d : ℕ) (hd : 4*k ≤ d)
    (hl : 2 * S (a % 10^(10000*k)) + k ≥ 9 * (10000*k))
    (hm : 2 * S (a / 10^(10000*k) % 10^(4*k)) + k ≥ 9 * (4*k))
    (hh : 2 * S (a / 10^(10000*k+d) % 10^(10000*k)) + k ≥ 9 * (10000*k)) :
    90008*k ≤ S a := by
  have h₁ := S_split a (10000*k)
  have h₂ := S_split (a / 10^(10000*k)) (4*k)
  have h₃ := S_split (a / 10^(10000*k) / 10^(4*k)) (d-4*k)
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    ← pow_add, ← pow_add, show 10000*k + 4*k + (d-4*k) = 10000*k+d by omega] at h₃
  rw [Nat.div_div_eq_div_mul, ← pow_add] at h₂
  have h₄ := S_split (a / 10^(10000*k+d)) (10000*k)
  omega

end Smith

