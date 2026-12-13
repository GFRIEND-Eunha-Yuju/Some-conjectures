import Mathlib

/-! Passing a height estimate from rooted trees to central and bicentral classes. -/
noncomputable section
open Finset Filter Topology

namespace Walsh

theorem shift_c (cHeight rHeight rLe : ℕ → ℕ → ℝ) (H : ℕ → ℕ) (ρ : ℝ)
    (hc : ∀ n h, 0 ≤ cHeight n h) (hr : ∀ n h, 0 ≤ rHeight n h)
    (hle : ∀ n h, cHeight n h ≤ rHeight n h)
    (hR : ∀ n j, rLe n j = ∑ h ∈ range (j+1), rHeight n h)
    (hρ : 0 < ρ)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n * rLe n (H n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n *
      ∑ h ∈ (range (n+1)).filter (· ≤ H n), cHeight n h) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro n
    exact mul_nonneg (by positivity) (sum_nonneg fun h _ => hc n h)
  · intro n
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hR]
    refine (sum_le_sum (fun h _ => hle n h)).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => hr n h))
    intro h hh
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hh).2)

theorem shift_b (bHeight rHeight rLe : ℕ → ℕ → ℝ) (H : ℕ → ℕ) (ρ : ℝ)
    (hb : ∀ n h, 0 ≤ bHeight n h) (hr : ∀ n h, 0 ≤ rHeight n h)
    (hle : ∀ n h, bHeight n h ≤ rHeight (n+1) (h+1))
    (hR : ∀ n j, rLe n j = ∑ h ∈ range (j+1), rHeight n h)
    (hρ : 0 < ρ) (hH : Monotone H)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n * rLe n (H n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n *
      ∑ h ∈ (range (n+1)).filter (· < H n), bHeight n h) atTop (𝓝 0) := by
  have ht' : Tendsto (fun n : ℕ => ((↑(n+1) : ℝ)^(5/2:ℝ) * ρ^n *
      rLe (n+1) (H (n+1)))) atTop (𝓝 0) := by
    have h := (ht.comp (tendsto_add_atTop_nat 1)).div_const ρ
    rw [zero_div] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, pow_succ]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' ?_ ?_
  · intro n
    exact mul_nonneg (by positivity) (sum_nonneg fun h _ => hb n h)
  · intro n
    refine mul_le_mul (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) (by norm_num))
      (by positivity)) ?_ (sum_nonneg fun h _ => hb n h) (by positivity)
    rw [hR, sum_range_succ']
    refine (sum_le_sum (fun h _ => hle n h)).trans ?_
    refine le_add_of_le_of_nonneg ?_ (hr _ _)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => hr _ _)
    intro h hh
    exact mem_range.mpr (lt_of_lt_of_le (mem_filter.mp hh).2 (hH (Nat.le_succ n)))

end Walsh
