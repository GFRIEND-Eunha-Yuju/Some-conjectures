import UpperBulkBase

namespace Q404
open Filter Real
private theorem reserve_grows :
    ∀ᶠ N : ℕ in atTop, log N ^ 21 ≤ (N : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(21:ℕ)) (by norm_num : (0 : ℝ) < 1)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 2)] with n hn hl
  change 2 ≤ log n at hl
  simpa [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ log n by linarith),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hn

theorem reserve_numerics (c : ℝ) (hc : 0<c) : ∀ᶠ N : ℕ in atTop,
    let h := reserve N
    let M := bulk N
    let k := ⌊log N ^12⌋₊
    let J := ⌊log N ^9⌋₊
    1 ≤ log N ∧ (N:ℝ)/(2*log N^4) ≤ (h:ℝ) ∧ 2*h ≤ N ∧
    ((k+M/J+2:ℕ):ℝ) < c*h/(8*log N^2) := by
  have H := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [reserve_grows, H.eventually (eventually_ge_atTop 2),
    H.eventually (eventually_gt_atTop (80/c))] with N hg h2 h80
  let L := log N
  change 2 ≤ L at h2
  change 80/c < L at h80
  change L ^ 21 ≤ (N:ℝ) at hg
  let h := reserve N
  let M := bulk N
  let k := ⌊L ^12⌋₊
  let J := ⌊L ^9⌋₊
  have h1 : 1 ≤ L := by linarith
  have h4 : 2 ≤ L^4 := h2.trans (le_self_pow₀ h1 (by decide))
  have h9 : 2 ≤ L^9 := h2.trans (le_self_pow₀ h1 (by decide))
  have h12 : 1 ≤ L^12 := one_le_pow₀ h1
  have h17 : 2 ≤ L^17 := h2.trans (le_self_pow₀ h1 (by decide))
  have h21 : 2 * L^4 ≤ (N:ℝ) := calc
    _ ≤ L^17 * L^4 := by gcongr
    _ = L^21 := by ring
    _ ≤ _ := hg
  have hh : (N:ℝ) / (2*L^4) ≤ (h:ℝ) := by
    have hf : (N:ℝ) / L^4 < h + (1:ℝ) := Nat.lt_floor_add_one _
    have ht : (2:ℝ) ≤ N / L^4 := (le_div_iff₀ (by positivity)).mpr h21
    rw [mul_comm (2:ℝ), ← div_div]; linarith
  have hhu : 2*h ≤ N := by
    have hf : (h:ℝ) ≤ N / L^4 := Nat.floor_le (by positivity)
    have ha := (le_div_iff₀ (by positivity)).mp hf
    have hb : 2*(h:ℝ) ≤ N := by nlinarith [Nat.cast_nonneg (α := ℝ) h]
    exact_mod_cast hb
  refine ⟨h1,hh,hhu,?_⟩
  have hk : (k:ℝ) ≤ L^12 := Nat.floor_le (by positivity)
  have hj : L^9 < (J:ℝ)+1 := Nat.lt_floor_add_one _
  have hq : ((M/J:ℕ):ℝ) * J ≤ N := by
    exact_mod_cast (Nat.div_mul_le_self M J).trans (show M ≤ N from
      (Nat.sub_le _ _).trans (Nat.div_le_self N 2))
  have hq' : ((M/J:ℕ):ℝ) * L^9 ≤ 2*N := by
    nlinarith [mul_le_mul_of_nonneg_left (show L^9 ≤ 2*(J:ℝ) by linarith)
      (Nat.cast_nonneg (α := ℝ) (M/J))]
  have hk' : ((k:ℝ)+2)*L^9 ≤ 3*N := calc
    _ ≤ (3*L^12)*L^9 := by gcongr; linarith
    _ = 3*L^21 := by ring
    _ ≤ _ := by gcongr
  have ha : ((k+M/J+2:ℕ):ℝ)*L^9 ≤ 5*N := by push_cast; linarith
  have hp : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hg
  have hl : 80 < c * L^3 := by
    have hh' := (div_lt_iff₀ hc).mp h80
    nlinarith [mul_le_mul_of_nonneg_left (show L ≤ L^3 from le_self_pow₀ h1 (by decide)) hc.le]
  have hb := (div_le_iff₀ (by positivity)).mp hh
  apply (lt_div_iff₀ (by positivity)).mpr
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*L^7 by positivity)
  change ((k+M/J+2:ℕ):ℝ) * (8*L^2) * (2*L^7) < c * (h:ℝ) * (2*L^7)
  calc
    _ = 16 * (((k+M/J+2:ℕ):ℝ)*L^9) := by ring
    _ ≤ 80*(N:ℝ) := by linarith
    _ < (c*L^3) * (N:ℝ) := by gcongr
    _ ≤ (c*L^3) * ((h:ℝ)*(2*L^4)) := by gcongr
    _ = _ := by ring

theorem tendsto_reserve : Tendsto reserve atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  have H := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [reserve_grows, H.eventually (eventually_ge_atTop (m+2:ℝ))] with n hg hl
  change (m:ℝ)+2 ≤ log n at hl
  have h1 : 1 ≤ log n := by linarith [Nat.cast_nonneg (α := ℝ) m]
  apply Nat.le_floor
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ log n ^17 * log n ^ 4 := by
      gcongr
      exact (show (m:ℝ) ≤ log n by linarith).trans (le_self_pow₀ h1 (by decide))
    _ = log n ^21 := by ring
    _ ≤ _ := hg

end Q404

