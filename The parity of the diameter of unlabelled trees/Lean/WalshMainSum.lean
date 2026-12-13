import WalshDom
import WalshSplit

open Filter Topology Finset
namespace Walsh

theorem mainSum_eq (ρ : ℝ) (r b : ℕ → ℝ) (K H : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    mainSum ρ r b K H n =
      ∑' k, (r k * ρ^k) * cut (normCount ρ b) K H n k := by
  rw [tsum_eq_sum (s := (range (n+1)).filter (fun k => 2*k ≤ n ∧ K k ≤ H n))]
  · unfold mainSum
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have ht := (mem_filter.mp hk).2
    have hkn : k ≤ n := by omega
    have hm : 0 < n-k := by omega
    have hm' : 0 < ((n-k:ℕ):ℝ) ^ (5/2 : ℝ) := by positivity
    unfold cut normCount
    rw [if_pos ht]
    calc
      _ = (n : ℝ) ^ (5/2 : ℝ) * (ρ^k * ρ^(n-k)) * (r k * b (n-k)) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      _ = _ := by field_simp
  · intro k hk
    have ht : ¬ (2*k ≤ n ∧ K k ≤ H n) := by
      intro ht
      exact hk (mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩)
    simp [cut, ht]

/-- A shrinking loss at the cutoff does not change the finite convolution. -/
theorem mainSum_conv (ρ : ℝ) (r b b' : ℕ → ℝ) (K H : ℕ → ℕ)
    (hw : ∀ k, 0 ≤ r k * ρ^k) (hs : HasSum (fun k => r k * ρ^k) 1)
    (hp : ∃ B, ∀ n, |normCount ρ b n| ≤ B)
    (hp' : ∃ B, ∀ n, |normCount ρ b' n| ≤ B)
    (herr : Tendsto (fun n => normCount ρ b n - normCount ρ b' n) atTop (𝓝 0))
    (hH : Tendsto H atTop atTop) :
    Tendsto (fun n => mainSum ρ r b' K H n -
      ∑' k, (r k * ρ^k) * normCount ρ b (n-k)) atTop (𝓝 0) := by
  obtain ⟨hb,hl⟩ := cut_spec (normCount ρ b') K H hp' hH
  have hll (k : ℕ) : Tendsto (fun n => cut (normCount ρ b') K H n k -
      normCount ρ b (n-k)) atTop (𝓝 0) := by
    have hk : Tendsto (fun n : ℕ => n-k) atTop atTop := by
      apply tendsto_atTop.2
      intro a
      filter_upwards [eventually_ge_atTop (a+k)] with n hn using by omega
    have h := (hl k).sub (herr.comp hk)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    ring
  apply (dom_limit (fun k => r k * ρ^k) (normCount ρ b)
    (cut (normCount ρ b') K H) hw hs hp hb hll).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mainSum_eq ρ r b' K H n hn]
end Walsh
