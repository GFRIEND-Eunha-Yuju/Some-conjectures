import Mathlib
open Filter Topology Finset
namespace Walsh

private theorem scaled_le (R : ℕ → ℝ) (C : ℝ) (hR : ∀ j, 0 ≤ R j)
    (bR : ∀ j : ℕ, R j * (j:ℝ)^(3/2:ℝ) ≤ C)
    (n k : ℕ) (hk : n < 2*k) :
    (n:ℝ)^(5/2:ℝ) * R k ≤ 4*C*n := by
  have h : (n:ℝ) ≤ 2*k := by exact_mod_cast hk.le
  have h2 : (2:ℝ)^(3/2:ℝ) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  calc
    _ = (n:ℝ)^(3/2:ℝ) * n * R k := by
      rw [show (5/2:ℝ) = 3/2+1 by norm_num, Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num), Real.rpow_one]
    _ ≤ (2*(k:ℝ))^(3/2:ℝ) * n * R k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) h (by norm_num)) (by positivity)) (hR k)
    _ = (2:ℝ)^(3/2:ℝ) * (R k * (k:ℝ)^(3/2:ℝ)) * n := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul h2 (bR k) (mul_nonneg (hR k) (by positivity)) (by norm_num)) (by positivity)

theorem tail_large (R U : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hR : ∀ j, 0 ≤ R j)
    (hU : ∀ j, 0 ≤ U j) (bR : ∀ j : ℕ, R j * (j:ℝ)^(3/2:ℝ) ≤ C)
    (bU : ∀ j : ℕ, U j * (j:ℝ)^(5/2:ℝ) ≤ C) :
    Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ∑ k ∈ (Finset.range (n+1)).filter
      (fun k => n < 2*k ∧ (n:ℝ)^(3/4:ℝ) ≤ ((n-k:ℕ):ℝ)), R k * U (n-k)) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun m => 4*C*C * (1 / (m:ℝ)^(7/6:ℝ))
  have hs : Summable f := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 7/6)).mul_left _
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s, hs'⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hs.hasSum ε hε)
  filter_upwards [ht.eventually (eventually_gt_atTop ((s.sup id : ℕ) : ℝ))] with n hn
  let t := (range (n+1)).filter (fun k => n < 2*k ∧ (n:ℝ)^(3/4:ℝ) ≤ ((n-k:ℕ):ℝ))
  have hm (k : ℕ) (hk : k ∈ t) : s.sup id < n-k := by
    exact_mod_cast hn.trans_le (mem_filter.mp hk).2.2
  have hd : Disjoint s (t.image (fun k => n-k)) := by
    refine disjoint_left.mpr ?_
    intro m hms hmt
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hmt
    exact (hm k hk).not_ge (le_sup (f := id) hms)
  have hs0 := hs' s le_rfl
  rw [Real.dist_eq, abs_lt] at hs0
  have hu := hs.sum_le_tsum (s ∪ t.image (fun k => n-k)) (fun m _ => by dsimp [f]; positivity)
  rw [sum_union hd, sum_image] at hu
  · change dist ((n:ℝ)^(5/2:ℝ) * ∑ k ∈ t, R k * U (n-k)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun k _ => mul_nonneg (hR k) (hU _))), Finset.mul_sum]
    refine lt_of_le_of_lt (b := ∑ k ∈ t, f (n-k)) (sum_le_sum ?_) (by linarith [hs0.1])
    intro k hk
    let m := n-k
    have hp : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (hm k hk)
    have hnk : (n:ℝ) ≤ (m:ℝ)^(4/3:ℝ) := by
      have e := Real.rpow_le_rpow (by positivity) (mem_filter.mp hk).2.2 (by norm_num : (0:ℝ) ≤ 4/3)
      rw [← Real.rpow_mul (by positivity), show (3/4:ℝ)*(4/3) = 1 by norm_num, Real.rpow_one] at e
      exact e
    calc
      _ = (n:ℝ)^(5/2:ℝ) * R k * U m := by rw [mul_assoc]
      _ ≤ 4*C*n * U m := mul_le_mul_of_nonneg_right (scaled_le R C hR bR n k (mem_filter.mp hk).2.1) (hU _)
      _ ≤ 4*C*(m:ℝ)^(4/3:ℝ) * U m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnk (by positivity)) (hU _)
      _ = 4*C*(U m * (m:ℝ)^(5/2:ℝ)) * (1 / (m:ℝ)^(7/6:ℝ)) := by
        rw [show (5/2:ℝ) = 4/3+7/6 by norm_num, Real.rpow_add hp]
        field_simp
      _ ≤ f (n-k) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bU m) (by positivity)) (by positivity)
  · intro a ha b hb hab
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    dsimp at hab
    omega

theorem tail_small (R : ℕ → ℝ) (T : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ j, 0 ≤ R j) (hT : ∀ n m, 0 ≤ T n m)
    (bR : ∀ j : ℕ, R j * (j:ℝ)^(3/2:ℝ) ≤ C)
    (bT : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) < (n:ℝ)^(3/4:ℝ) → T n m ≤ 1/(n:ℝ)^4) :
    Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ∑ k ∈ (Finset.range (n+1)).filter
      (fun k => n < 2*k ∧ ((n-k:ℕ):ℝ) < (n:ℝ)^(3/4:ℝ)), R k * T n (n-k)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => 8*C / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity)
      (sum_nonneg fun k _ => mul_nonneg (hR k) (hT n _))
  filter_upwards [bT, eventually_ge_atTop 1] with n hn h
  have hp : 0 < (n:ℝ) := by exact_mod_cast h

  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ range (n+1), 4*C*n*(1/(n:ℝ)^4) := by
      refine le_trans (sum_le_sum (g := fun _ => 4*C*n*(1/(n:ℝ)^4)) ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
      intro k hk
      rw [← mul_assoc]
      exact mul_le_mul (scaled_le R C hR bR n k (mem_filter.mp hk).2.1)
        (hn _ (mem_filter.mp hk).2.2) (hT _ _) (by positivity)
    _ = ((n:ℝ)+1)*(4*C*n*(1/(n:ℝ)^4)) := by simp
    _ ≤ (2*(n:ℝ))*(4*C*n*(1/(n:ℝ)^4)) :=
      mul_le_mul_of_nonneg_right (by linarith [show (1:ℝ) ≤ n by exact_mod_cast h]) (by positivity)
    _ = _ := by field_simp; ring
end Walsh

