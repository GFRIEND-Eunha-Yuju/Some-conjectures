import Mathlib

namespace Q476.Algo

/-- Round a rational upper bound up to a power of two, returning its exponent. -/
def dyadic (u : ℚ) : ℕ := Nat.clog 2 ⌈u⌉₊

theorem dyadic_le_iff (u : ℚ) (n : ℕ) :
    dyadic u ≤ n ↔ u ≤ (2 : ℚ) ^ n := by
  rw [dyadic, Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ)), Nat.ceil_le]
  norm_cast

/-- A factor-two rational enclosure costs at most two units of logarithmic height. -/
theorem dyadic_bounds (u : ℚ) (h : ℝ) (hu : 1 ≤ u) (hh : 0 ≤ h)
    (hlo : Real.exp h ≤ (u : ℝ)) (hhi : (u : ℝ) ≤ 2 * Real.exp h) :
    h ≤ (dyadic u : ℝ) * Real.log 2 ∧ (dyadic u : ℝ) * Real.log 2 ≤ h + 2 := by
  constructor
  · have hpow : (u : ℝ) ≤ (2 : ℝ) ^ dyadic u := by
      exact_mod_cast (dyadic_le_iff u (dyadic u)).mp le_rfl
    have hlog := Real.log_le_log (Real.exp_pos h) (hlo.trans hpow)
    rwa [Real.log_exp, Real.log_pow] at hlog
  · cases hd : dyadic u with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      linarith only [hh]
    | succ n =>
      have hlt : (2 : ℚ) ^ n < u := by
        apply lt_of_not_ge
        intro hle
        have hbound := (dyadic_le_iff u n).mpr hle
        rw [hd] at hbound
        exact Nat.not_succ_le_self n hbound
      have hpow : (2 : ℝ) ^ n ≤ (u : ℝ) := by exact_mod_cast hlt.le
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n) hpow
      rw [Real.log_pow] at hlog
      have hpos : (0 : ℝ) < (u : ℝ) :=
        lt_of_lt_of_le zero_lt_one (by exact_mod_cast hu)
      have hupper := Real.log_le_log hpos hhi
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos h).ne',
        Real.log_exp] at hupper
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hlog, hupper, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The same executable exponent works for a degree-scaled logarithmic height. -/
theorem dyadic_scaled_bounds (u : ℚ) (D : ℕ) (h : ℝ) (hu : 1 ≤ u) (hh : 0 ≤ h)
    (hlo : Real.exp ((D : ℝ) * h) ≤ (u : ℝ))
    (hhi : (u : ℝ) ≤ 2 * Real.exp ((D : ℝ) * h)) :
    (D : ℝ) * h ≤ (dyadic u : ℝ) * Real.log 2 ∧
      (dyadic u : ℝ) * Real.log 2 ≤ (D : ℝ) * h + 2 :=
  dyadic_bounds u ((D : ℝ) * h) hu (mul_nonneg (Nat.cast_nonneg D) hh) hlo hhi

/-- Convert bounds on the multiplicative height before taking its degree root. -/
theorem dyadic_height_bounds (u : ℚ) (D : ℕ) (H h : ℝ) (hD : 0 < D)
    (hH : 1 ≤ H) (heq : h = Real.log H / (D : ℝ))
    (hlo : H ≤ (u : ℝ)) (hhi : (u : ℝ) ≤ 2 * H) :
    (D : ℝ) * h ≤ (dyadic u : ℝ) * Real.log 2 ∧
      (dyadic u : ℝ) * Real.log 2 ≤ (D : ℝ) * h + 2 := by
  have hpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hscale : (D : ℝ) * h = Real.log H := by
    rw [heq, mul_div_cancel₀ _ hpos.ne']
  rw [hscale]
  apply dyadic_bounds u (Real.log H) (by exact_mod_cast hH.trans hlo) (Real.log_nonneg hH)
  · rwa [Real.exp_log (zero_lt_one.trans_le hH)]
  · rwa [Real.exp_log (zero_lt_one.trans_le hH)]

end Q476.Algo
