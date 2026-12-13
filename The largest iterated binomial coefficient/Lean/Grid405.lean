import Base405
open Filter Topology
namespace Bruckman
theorem logerr (B : ℝ) :
    Tendsto (fun n : ℕ => 2 * B * Real.log (n+1) / n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / ((n:ℝ)+1)) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    exact h
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have h := (hl.mul ht).const_mul (2*B)
  rw [zero_mul, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

theorem compare_grid {d n k j : ℕ} {B : ℝ} (hn : 2 ≤ n)
    (h : C d n j ≤ C d n k) (hj : 0 < C d n j)
    (e : ∀ t ∈ [j,k], |Real.log (C d n t) - (n:ℝ)^(d+1) * F d ((t:ℝ)/n)| ≤
      B * (n:ℝ)^d * Real.log (n+1)) :
    F d ((j:ℝ)/n) - 2 * B * Real.log (n+1) / n ≤ F d ((k:ℝ)/n) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hh := Real.log_le_log (show (0:ℝ) < C d n j by exact_mod_cast hj)
    (show (C d n j : ℝ) ≤ C d n k by exact_mod_cast h)
  rw [sub_le_comm, le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (pow_pos hp d)
  simp only [pow_succ] at e
  linarith only [(abs_le.mp (e j (by simp))).1, (abs_le.mp (e k (by simp))).2, hh]
end Bruckman


