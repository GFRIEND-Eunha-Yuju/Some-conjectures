import Mathlib
open Filter Topology
namespace Walsh

/-- Lipschitz error from inserting a decoration, then changing the scale.
The observable takes values in [0,1]. -/
noncomputable def metricErr (L : ℝ) (n k : ℕ) : ℝ :=
  if k < n then min 1 (L * (((2:ℝ)*k+1)/Real.sqrt n +
    n * (1/Real.sqrt (n-k:ℕ) - 1/Real.sqrt n))) else 0

theorem metricErr_le (L : ℝ) (n k : ℕ) : metricErr L n k ≤ 1 := by
  unfold metricErr
  split
  · exact min_le_left _ _
  · norm_num

theorem metricErr_nonneg {L : ℝ} (hL : 0 ≤ L) (n k : ℕ) : 0 ≤ metricErr L n k := by
  unfold metricErr
  split
  · next h =>
      have hm : 0 < n-k := by omega
      refine le_min zero_le_one (mul_nonneg hL (add_nonneg (by positivity)
        (mul_nonneg (by positivity) (sub_nonneg.mpr ?_))))
      exact one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n k))
  · exact le_rfl

theorem scale_diff (n k : ℕ) (hk : k < n) :
    (n:ℝ) * (1/Real.sqrt (n-k:ℕ) - 1/Real.sqrt n) ≤ k / Real.sqrt (n-k:ℕ) := by
  have hm : 0 < n-k := by omega
  have hn : 0 < n := by omega
  let a := Real.sqrt n
  let b := Real.sqrt (n-k:ℕ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n k)
  have hna : (n:ℝ) = a^2 := (Real.sq_sqrt (by positivity)).symm
  have hnb : (n:ℝ) - k = b^2 := by
    unfold b
    rw [Real.sq_sqrt (by positivity), Nat.cast_sub hk.le]
  change (n:ℝ)*(1/b-1/a) ≤ (k:ℝ)/b
  rw [hna]
  have he : (k:ℝ) = a^2-b^2 := by linarith
  rw [he]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hab hb.le, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab hb.le) ha.le]

theorem metricErr_tendsto {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    Tendsto (fun n => metricErr L n k) atTop (𝓝 0) := by
  have hsub : Tendsto (fun n : ℕ => n-k) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a+k)] with n hn using by omega
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => ((2:ℝ)*k+1)/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h2 : Tendsto (fun n : ℕ => (k:ℝ)/Real.sqrt (n-k:ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hs.comp hsub)
  have h := (h1.add h2).const_mul L
  rw [add_zero, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun n => metricErr_nonneg hL n k)) ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [metricErr, if_pos hn]
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (scale_diff n k hn)) hL)
end Walsh
