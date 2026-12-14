import Q472.Arithmetic.AlgebraicBound

/-!
An integer annihilator for the reciprocal squared-norm difference gives
a rational gap above the unit circle, uniform over all coefficients
bounded by the same natural number.
-/

namespace Q472.Arithmetic.NormGap

theorem gap (z : ℂ) (N : ℕ) (hz : 1 < ‖z‖) (f : Polynomial ℤ)
    (hf : f ≠ 0) (hc : ∀ i, (f.coeff i).natAbs ≤ N)
    (he : f.eval₂ (Int.castRingHom ℂ) (z * star z - 1)⁻¹ = 0) :
    1 + 1 / ((3 * (N + 1) : ℕ) : ℝ) ≤ ‖z‖ := by
  have hsq : 0 < ‖z‖ ^ 2 - 1 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  have heq : z * star z - 1 = ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sub, Complex.ofReal_one]
  have hinv := AlgebraicBound.norm_lt f _ N hf hc he
  rw [norm_inv, heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq,
    ← one_div] at hinv
  have hprod := (div_lt_iff₀ hsq).mp hinv
  push_cast
  suffices 1 / (3 * ((N : ℝ) + 1)) ≤ ‖z‖ - 1 by linarith only [this]
  apply (div_le_iff₀ (by positivity : 0 < 3 * ((N : ℝ) + 1))).mpr
  rcases le_total 2 ‖z‖ with hlarge | hsmall
  · have hd : 1 ≤ 3 * ((N : ℝ) + 1) := by
      linarith only [show 0 ≤ (N : ℝ) by positivity]
    exact hd.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hlarge]))
  · have hs : ‖z‖ ^ 2 - 1 ≤ 3 * (‖z‖ - 1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hsmall)]
    calc
      1 ≤ (1 + (N : ℝ)) * (‖z‖ ^ 2 - 1) := hprod.le
      _ ≤ (1 + (N : ℝ)) * (3 * (‖z‖ - 1)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (‖z‖ - 1) * (3 * ((N : ℝ) + 1)) := by ring

end Q472.Arithmetic.NormGap
