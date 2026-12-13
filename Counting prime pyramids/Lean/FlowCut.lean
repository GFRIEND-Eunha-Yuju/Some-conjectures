import Mathlib
namespace Q404

theorem flowCut {x t c D δ η e : ℝ} (hx : 0 ≤ x) (_ht : 0 ≤ t)
    (hc : 0 < c) (hc' : c < 1/4) (hη : η = c/100)
    (hD : 0 < D) (hδ : 0 < δ) (he : 0 ≤ e)
    (hd : D*(x-t-η*(x+t)) ≤ e)
    (hexp : c*D*x - max (t-x) 0*(1+η)*D ≤ e) :
    δ*(x-t+η*(x+t)) ≤ 2*δ/D*e := by
  have h : D * (x-t+η*(x+t)) ≤ 2*e := by
    subst η
    have hcx := mul_nonneg (mul_nonneg hc.le hD.le) hx
    rcases le_total t x with ht | ht
    · rw [max_eq_right (sub_nonpos.mpr ht)] at hexp
      have hdiff := mul_nonneg (mul_nonneg hc.le hD.le) (sub_nonneg.mpr ht)
      linarith only [hd, hexp, hcx, hdiff]
    · rw [max_eq_left (sub_nonneg.mpr ht)] at hexp
      have hdiff := mul_nonneg (mul_nonneg (show 0 ≤ 1 - 3*c/100 by linarith) hD.le)
        (sub_nonneg.mpr ht)
      linarith only [hexp, he, hcx, hdiff]
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  linarith only [mul_le_mul_of_nonneg_left h hδ.le]

end Q404
