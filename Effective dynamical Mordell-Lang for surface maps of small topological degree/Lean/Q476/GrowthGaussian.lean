import Mathlib

namespace Q476.Growth

noncomputable def gaussian (z : ℚ × ℚ) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

def distSq (u v : ℚ × ℚ) : ℚ :=
  (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

theorem distSq_eq (u v : ℚ × ℚ) :
    (distSq u v : ℝ) = ‖gaussian u - gaussian v‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [distSq, gaussian, sq]

private theorem gaussian_close (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : ℚ × ℚ, ‖gaussian z - x‖ < δ := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (lt_add_of_pos_right x.re (half_pos hδ))
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (lt_add_of_pos_right x.im (half_pos hδ))
  refine ⟨(a, b), lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_⟩
  simp only [Complex.sub_re, Complex.sub_im]
  have re : (gaussian (a, b)).re = (a : ℝ) := by simp [gaussian]
  have im : (gaussian (a, b)).im = (b : ℝ) := by simp [gaussian]
  rw [re, im, abs_of_pos (sub_pos.mpr ha), abs_of_pos (sub_pos.mpr hb)]
  linarith only [ha', hb']

/-- One rational center satisfies both the distance test and the residual test. -/
theorem near_gaussian (f : ℂ → ℂ) (hf : Continuous f) (x : ℂ) (hx : f x = 0)
    {ε : ℚ} (hε : 0 < ε) (r : ℕ) :
    ∃ z : ℚ × ℚ, ‖gaussian z - x‖ < (ε : ℝ) ∧
      ‖f (gaussian z)‖ ^ 2 < ((ε : ℝ) ^ r) ^ 2 := by
  have hpos : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨δ, hδ, small⟩ := Metric.continuousAt_iff.mp
    (hf.continuousAt (x := x)) _ (pow_pos hpos r)
  obtain ⟨z, hz⟩ := gaussian_close x (lt_min hpos hδ)
  refine ⟨z, (lt_min_iff.mp hz).1, ?_⟩
  have close : dist (gaussian z) x < δ := by
    rw [dist_eq_norm]
    exact (lt_min_iff.mp hz).2
  have residual : ‖f (gaussian z)‖ < (ε : ℝ) ^ r := by
    simpa only [hx, dist_zero_right] using small close
  exact pow_lt_pow_left₀ residual (norm_nonneg _) (by decide)

end Q476.Growth
