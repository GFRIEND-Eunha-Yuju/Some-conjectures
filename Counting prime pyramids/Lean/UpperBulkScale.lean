import UpperBulkBase

namespace Q404
open Real Filter Asymptotics

lemma log_large (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop a)

lemma reserve_size : ∀ᶠ n : ℕ in atTop,
    (reserve n:ℝ) + 1 ≤ 2 * ((n:ℝ)/log n ^ 4) := by
  have h := (isLittleO_log_rpow_rpow_atTop 4 zero_lt_one).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, log_large 1] with n hn hl
  have hp : 0 < log n := by linarith
  have hh : log n ^ 4 ≤ (n:ℝ) := by simpa [Real.norm_eq_abs,abs_of_nonneg, hp.le] using hn
  have hh' : 1 ≤ (n:ℝ) / log n ^ 4 := (one_le_div (by positivity)).mpr hh
  have hr : (reserve n:ℝ) ≤ n/log n ^ 4 := Nat.floor_le (by positivity)
  linarith

lemma bulk_pos : ∀ᶠ n : ℕ in atTop, 0 < bulk n := by
  filter_upwards [reserve_size, log_large 4,eventually_gt_atTop (0:ℕ)] with n hr hl hn
  have hp : 0 < log n := by linarith
  have h4 : 8 ≤ log n ^ 4 := by nlinarith [show (4:ℝ)^4 ≤ log n ^ 4 from pow_le_pow_left₀ (by norm_num) hl _]
  have hs : 2 * ((n:ℝ)/log n ^ 4) ≤ n / 4 := by
    field_simp
    nlinarith
  have hh : 4 * (reserve n + 1) ≤ n := by
    exact_mod_cast (show 4 * ((reserve n:ℝ) + 1) ≤ n by linarith)
  unfold bulk
  omega

theorem bulk_expansion :
    (fun n : ℕ => (bulk n:ℝ) - n/2) =O[atTop] (fun n => (n:ℝ) / log n ^ 4) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [reserve_size] with n h
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (n:ℝ)/log n ^ 4 by positivity)]
  have hu : (2:ℝ)*bulk n ≤ n := by exact_mod_cast (show 2*bulk n ≤ n by unfold bulk; omega)
  have hv : (n:ℝ) ≤ 2*bulk n + 2*reserve n + 1 := by
    exact_mod_cast (show n ≤ 2*bulk n + 2*reserve n + 1 by unfold bulk; omega)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Q404
