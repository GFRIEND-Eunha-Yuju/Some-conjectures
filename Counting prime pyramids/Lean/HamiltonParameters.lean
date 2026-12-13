import Mathlib
open Filter Real Asymptotics
namespace Q404

private theorem growthHam : ∀ᶠ n : ℕ in atTop, log n ^ 100 ≤ n := by
  have h := (isLittleO_log_rpow_rpow_atTop 100 (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [show (100 : ℝ) = (↑(100:ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hn
  simpa only [Real.norm_eq_abs, Real.rpow_one, one_mul, Nat.abs_cast,
    abs_of_nonneg (show 0 ≤ log n ^ 100 by positivity)] using hn

theorem hamilton_parameters (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
    let γ := 1/(2 * log n)
    let τ := γ/16
    let ν := c/(100 * log n ^ 2)
    let d := ⌈64 * ν⁻¹ ^ 2⌉₊
    0 < ν ∧ ν ≤ τ ∧ τ ≤ γ/16 ∧ γ < 1 ∧ 8 ≤ d ∧ 64 ≤ d * ν^2 ∧
    10^8 * (d:ℝ)^2 * ν⁻¹^6 * log n ^ 2 ≤ n ∧ 3 ≤ n ∧ 1024 < n * ν ^ 3 ∧
    2 * ν * n ≤ c*n/log n*τ := by
  filter_upwards [growthHam, eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max (10^8 : ℝ) (100/c)))] with n hn hn' h
  let L := log n
  change max (10^8 : ℝ) (100/c) ≤ L at h
  have hL := (le_max_left _ _).trans h
  have hL' := (le_max_right _ _).trans h
  have hl : 1 ≤ L := by linarith
  have hlp : 0 < L := by linarith
  let ν := c/(100 * L ^ 2)
  let d := ⌈64 * ν⁻¹ ^ 2⌉₊
  have hv : 0 < ν := by unfold ν; positivity
  have hv1 : ν ≤ 1 := by unfold ν; rw [div_le_iff₀ (by positivity)]; nlinarith only [hl,hc']
  have hv2 : ν⁻¹ ≤ L ^ 3 := by
    unfold ν
    rw [inv_div]
    calc
      _ = 100/c * L^2 := by ring
      _ ≤ L * L^2 := by gcongr
      _ = _ := by ring
  have hd := Nat.le_ceil (64 * ν⁻¹ ^ 2)
  have hd8 : 8 ≤ d := by
    have hi : 1 ≤ ν⁻¹ := one_le_inv₀ hv |>.mpr hv1
    have : (8 : ℝ) ≤ d := le_trans (by nlinarith only [hi]) hd
    exact_mod_cast this
  have hd7 : (d:ℝ) ≤ L^7 := by
    calc
      _ ≤ 64 * ν⁻¹ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64 * ν⁻¹ ^ 2)).le
      _ ≤ 64 * (L^3)^2 + 1 := by gcongr
      _ ≤ 65 * L^6 := by linarith [one_le_pow₀ hl (n := 6)]
      _ ≤ L * L^6 := by gcongr; linarith
      _ = _ := by ring
  refine ⟨hv,?_,le_rfl,?_,hd8,?_,?_,hn',?_,?_⟩
  · change ν ≤ 1/(2*L)/16
    unfold ν
    field_simp
    linarith
  · exact (div_lt_one (by positivity : 0 < 2*L)).mpr (by linarith)
  · change 64 ≤ (d:ℝ) * ν^2
    rw [← div_le_iff₀ (by positivity),div_eq_mul_inv,← inv_pow]
    exact hd
  · change 10^8 * (d:ℝ)^2 * ν⁻¹^6 * L^2 ≤ n
    calc
      _ ≤ L * (L^7)^2 * (L^3)^6 * L^2 := by gcongr
      _ = L^35 := by ring
      _ ≤ L^100 := pow_le_pow_right₀ hl (by decide)
      _ ≤ _ := hn
  · change 1024 < (n:ℝ) * ν^3
    rw [← div_lt_iff₀ (by positivity),div_eq_mul_inv,← inv_pow]
    calc
      _ ≤ 1024 * (L^3)^3 := by gcongr
      _ < L * (L^3)^3 := by gcongr; linarith only [hL]
      _ = L^10 := by ring
      _ ≤ L^100 := pow_le_pow_right₀ hl (by decide)
      _ ≤ _ := hn
  · change 2 * ν * n ≤ c*n/L*(1/(2*L)/16)
    unfold ν
    field_simp
    nlinarith only [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)]
end Q404

