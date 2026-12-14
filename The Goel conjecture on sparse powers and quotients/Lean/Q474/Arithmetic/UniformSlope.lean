import Q474.Arithmetic.ExpandingProduct

/-! An integral scale independent of the expanding place and root. -/
open OAI.NumberTheory.Transcendence.Arith
namespace Q474.Arithmetic
variable {K : Type} [Field K] [NumberField K]

theorem norm_log_lower (v : FinPlace K) :
    (1 : ℝ) / 2 ≤ Real.log v.asIdeal.absNorm := by
  have hp : 0 < (v.asIdeal.absNorm : ℝ) := by
    rw [← v.step_pow_deg]
    exact pow_pos (lt_trans zero_lt_one v.one_lt_step) _
  have hn : 0 < v.asIdeal.absNorm := by exact_mod_cast hp
  have hne : v.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  have h₂ : (2 : ℝ) ≤ v.asIdeal.absNorm := by
    exact_mod_cast (show 2 ≤ v.asIdeal.absNorm by omega)
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  exact le_trans (by linarith : (1 : ℝ) / 2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) h₂)

theorem expanding_scale (v : FinPlace K) (x : K) (hx : 1 < v.valuation K x)
    (linear : ℝ) (hl : 4 * (Module.finrank ℚ K : ℝ) * linear ≤ 1) :
    1 ≤ 4 * (Module.finrank ℚ K : ℝ) *
      ((Place.fin v).weight * Real.log (v.abv x) - linear) := by
  have hn : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact (not_lt_of_ge zero_le_one) hx
  have hv : v.valuation K x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hpos : 0 < WithZero.log (v.valuation K x) := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_zero, WithZero.exp_log hv]
    exact hx
  have hk : (1 : ℝ) ≤ ((WithZero.log (v.valuation K x) : ℤ) : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ WithZero.log (v.valuation K x) by omega)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have he : (Module.finrank ℚ K : ℝ) * ((Place.fin v).weight * Real.log (v.abv x)) =
      ((WithZero.log (v.valuation K x) : ℤ) : ℝ) * Real.log v.asIdeal.absNorm := by
    rw [v.abv_eq_step hn, Real.log_zpow, Place.weight, Place.deg_fin,
      ← v.step_pow_deg, Real.log_pow]
    field_simp
  have hlow := mul_le_mul hk (norm_log_lower v) (by norm_num) (by linarith)
  linarith only [hl, he, hlow]

end Q474.Arithmetic
