import Mathlib

open Filter Topology Finset
namespace Walsh.Otter

private theorem near_mix (c : ℕ → ℝ) (a A μ : ℝ) (hμ : 1 ≤ μ)
    (hc : Tendsto (fun k => c k * (k:ℝ)^a) atTop (𝓝 A)) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, |μ*k - n| < δ*n →
      |c k * (n:ℝ)^a - A * μ^a| < ε := by
  have hp : 0 < μ := by linarith
  have hcont : ContinuousAt (fun x : ℝ × ℝ => x.1 * (μ / x.2)^a) (A, 1) := by
    apply continuousAt_fst.mul
    exact (continuousAt_const.div continuousAt_snd (by norm_num)).rpow_const (Or.inl (by simp [hp.ne']))
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hcont ε he
  obtain ⟨K,hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hc δ hd)
  refine ⟨min δ (1/2), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*μ*(K:ℝ)))] with n hn
  change 2*μ*(K:ℝ) < n at hn
  have hn0 : 0 < (n:ℝ) := by exact lt_of_le_of_lt (by positivity) hn
  intro k hk
  have hh := hk.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le)
  have hkK : (K:ℝ) < k := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [(abs_lt.mp hh).1]
  have hk0 : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hkK
  have hr : dist (μ*k/(n:ℝ)) 1 < δ := by
    rw [Real.dist_eq, div_sub_one hn0.ne', abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    exact hk.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le)
  have hh' := h (x := (c k * (k:ℝ)^a, μ*k/(n:ℝ))) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hK k (by exact_mod_cast hkK.le), hr⟩)
  simp only [Real.dist_eq, div_one] at hh'
  rwa [mul_assoc, ← Real.mul_rpow hk0.le (by positivity : 0 ≤ μ / (μ*k/(n:ℝ))),
    show (k:ℝ) * (μ / (μ*k/(n:ℝ))) = n by field_simp] at hh'

set_option maxHeartbeats 800000 in
theorem mixture (c : ℕ → ℝ) (a A μ : ℝ) (ha : 0 < a) (ha3 : a ≤ 3) (hμ : 1 ≤ μ)
    (hc : Tendsto (fun k => c k * (k:ℝ)^a) atTop (𝓝 A))
    (f : ℕ → ℕ → ℝ) (hf : ∀ n k, 0 ≤ f n k)
    (hm : Tendsto (fun n => ∑ k ∈ Finset.range (n+1), f n k) atTop (𝓝 (1/μ)))
    (ht : ∀ ε > (0:ℝ), ∃ q ∈ Set.Ioo (0:ℝ) 1, ∀ n k : ℕ, k ≤ n → ε*n ≤ |μ*k - n| → f n k ≤ q^n) :
    Tendsto (fun n => (∑ k ∈ Finset.range (n+1), c k * f n k) * (n : ℝ)^a)
      atTop (𝓝 (A * μ^a / μ)) := by
  let B := A * μ^a
  obtain ⟨D,hD⟩ := hc.abs.bddAbove_range
  let M := max |c 0| D
  have hm0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM (k : ℕ) : |c k| ≤ M := by
    by_cases h : k = 0
    · subst k; exact le_max_left _ _
    have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hd : |c k * (k:ℝ)^a| ≤ D := hD ⟨k,rfl⟩
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hd
    exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hk1 ha.le)).trans
      (hd.trans (le_max_right _ _))
  have hp : 0 < μ := by linarith
  have hm2 := hm.eventually (gt_mem_nhds (show 1/μ < 2 by rw [div_lt_iff₀ hp]; linarith))
  have hmain := hm.const_mul B
  rw [show B * (1/μ) = A * μ^a / μ by simp [B, div_eq_mul_inv]] at hmain
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hdn⟩ := near_mix c a A μ hμ hc (ε/8) (by positivity)
  obtain ⟨q,hq,hqt⟩ := ht δ hd
  have hq0 := hq.1
  have ht4 := (tendsto_pow_const_mul_const_pow_of_lt_one 4 hq0.le hq.2).const_mul (2*(M+|B|))
  rw [mul_zero] at ht4
  filter_upwards [hdn, hm2, Metric.tendsto_nhds.mp hmain (ε/2) (by positivity),
    ht4.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)), eventually_ge_atTop 1] with n hnear hmass hclose htail hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh (k : ℕ) (hk : k ∈ range (n+1)) :
      |(c k * (n:ℝ)^a - B) * f n k| ≤ ε/8 * f n k + (M+|B|)*(n:ℝ)^3*q^n := by
    rw [abs_mul, abs_of_nonneg (hf n k)]
    by_cases h : |μ*k - n| < δ*n
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hnear k h).le (hf n k)) (by positivity)
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hf n k))
    apply mul_le_mul _ (hqt n k (Nat.le_of_lt_succ (mem_range.mp hk)) (le_of_not_gt h)) (hf n k) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), add_mul]
    apply add_le_add
    · apply mul_le_mul (hM k) _ (by positivity) hm0
      exact (Real.rpow_le_rpow_of_exponent_le hn1 ha3).trans_eq (by norm_num)
    · exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hn1)
  apply lt_of_le_of_lt (dist_triangle _ (B * ∑ k ∈ range (n+1), f n k) _)
  refine lt_of_lt_of_le (add_lt_add ?_ hclose) (by exact le_of_eq (add_halves ε))
  rw [Real.dist_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (Finset.sum_le_sum (s := range (n+1)) (g := fun k => ε/8 * f n k + (M+|B|)*(n:ℝ)^3*q^n) (fun k hk => ?_)) ?_
  · rw [show c k * f n k * (n:ℝ)^a - B * f n k = (c k * (n:ℝ)^a - B) * f n k by ring]
    exact hh k hk
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_range, nsmul_eq_mul]
    push_cast
    have htail' : 2*(M+|B|)*((n:ℝ)^4*q^n) < ε/4 := htail
    have hmass' : ∑ k ∈ range (n+1), f n k < 2 := hmass
    have hineq := mul_le_mul_of_nonneg_right (show (n:ℝ)+1 ≤ 2*n by linarith)
      (show 0 ≤ (M+|B|)*(n:ℝ)^3*q^n by positivity)
    linarith [mul_lt_mul_of_pos_left hmass' he]

end Walsh.Otter

