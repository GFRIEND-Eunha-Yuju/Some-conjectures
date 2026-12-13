import WalshDom
open Filter Topology Finset
namespace Walsh

theorem err_limit (ρ : ℝ) (r b : ℕ → ℝ) (err : ℕ → ℕ → ℝ) (B E : ℝ)
    (_hB : 0 ≤ B) (hE : 0 ≤ E) (hb : ∀ n : ℕ, |(n:ℝ)^(5/2:ℝ) * ρ^n * b n| ≤ B)
    (herr : ∀ n k, 0 ≤ err n k) (he : ∀ n k, err n k ≤ E)
    (ht : ∀ k, Tendsto (fun n => err n k) atTop (𝓝 0))
    (hs : HasSum (fun k => r k * ρ^k) 1) (hr : ∀ k, 0 ≤ r k * ρ^k) :
    Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n *
      ∑ k ∈ (range (n+1)).filter (fun k => 2*k ≤ n), r k * (err n k * b (n-k))) atTop (𝓝 0) := by
  let p : ℕ → ℝ := fun n => (n:ℝ)^(5/2:ℝ) * ρ^n * b n
  obtain ⟨D,hD⟩ := (cut_spec p (fun _ => 0) id ⟨B,hb⟩ tendsto_id).1
  let P := cut p (fun _ => 0) id
  have hu : Tendsto (fun n => ∑' k, (r k * ρ^k) * (P n k * err n k)) atTop
      (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => (r k * ρ^k) * (D*E))
      (hs.summable.mul_right _) (fun k => ?_) (Eventually.of_forall fun n k => ?_)
    · have h : Tendsto (fun n => r k * ρ^k * (D * err n k)) atTop (𝓝 0) := by
        simpa using ((ht k).const_mul D).const_mul (r k * ρ^k)
      refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) h
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr k), abs_mul, abs_of_nonneg (herr n k)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD n k) (herr n k)) (hr k)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr k), abs_mul, abs_of_nonneg (herr n k)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hD n k) (he n k) (herr n k)
        ((abs_nonneg _).trans (hD n k))) (hr k)
  rw [tsum_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [tsum_eq_sum (s := (range (n+1)).filter (fun k => 2*k ≤ n))]
  · rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have ht' := (mem_filter.mp hk).2
    have hkn : k ≤ n := by omega
    have hm : 0 < n-k := by omega
    have hm' : 0 < ((n-k:ℕ):ℝ) ^ (5/2 : ℝ) := by positivity
    dsimp only [P, cut, p, id]
    rw [if_pos ⟨ht',Nat.zero_le _⟩]
    symm
    calc
      _ = (n : ℝ) ^ (5/2 : ℝ) * (ρ^k * ρ^(n-k)) * (r k * (err n k * b (n-k))) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      _ = _ := by field_simp
  · intro k hk
    have hu' : ¬ 2*k ≤ n := by
      intro h
      exact hk (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
    simp [P, cut, hu']
end Walsh
