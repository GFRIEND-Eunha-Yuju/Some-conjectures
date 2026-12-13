import Mathlib

open Set Filter Topology
namespace Q405

theorem strict_max_limit {f : ℝ → ℝ} {θ : ℝ} {y : ℕ → ℝ}
    (hc : ContinuousOn f (Set.Icc 0 1))
    (hm : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ θ → f x < f θ)
    (hy : ∀ᶠ n in atTop, y n ∈ Set.Icc (0 : ℝ) 1)
    (ht : Tendsto (f ∘ y) atTop (𝓝 (f θ))) : Tendsto y atTop (𝓝 θ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S := Icc (0 : ℝ) 1 ∩ {x | ε ≤ dist x θ}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases h : S.Nonempty
  · obtain ⟨a, ha, hmax⟩ := hS.exists_isMaxOn h (hc.mono inter_subset_left)
    have hne : a ≠ θ := by
      intro he
      have hd : ε ≤ dist a θ := ha.2
      rw [he, dist_self] at hd
      exact hε.not_ge hd
    filter_upwards [hy, ht.eventually (lt_mem_nhds (hm a ha.1 hne))] with n hn hn'
    exact lt_of_not_ge fun hd => (not_le_of_gt (show f a < f (y n) from hn')) (hmax ⟨hn, hd⟩)
  · filter_upwards [hy] with n hn
    exact lt_of_not_ge fun hd => h ⟨y n, hn, hd⟩

theorem floor_limit {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * θ⌋₊ : ℝ) / n) atTop (𝓝 θ) := by
  have ht : Tendsto (fun n : ℕ => θ - 1 / (n : ℝ)) atTop (𝓝 θ) := by
    simpa using (tendsto_const_nhds (x := θ)).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [Nat.lt_floor_add_one ((n : ℝ) * θ)]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hp, mul_comm θ]
    exact Nat.floor_le (mul_nonneg hp.le hθ.1.le)

theorem floor_interior {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊(n : ℝ) * θ⌋₊ ∧ ⌊(n : ℝ) * θ⌋₊ < n := by
  filter_upwards [(floor_limit hθ).eventually (Ioo_mem_nhds hθ.1 hθ.2),
    eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hl := (lt_div_iff₀ hp).mp hn.1
  have hu := (div_lt_iff₀ hp).mp hn.2
  rw [zero_mul] at hl
  rw [one_mul] at hu
  exact ⟨Nat.succ_le_of_lt (by exact_mod_cast hl), by exact_mod_cast hu⟩

end Q405
