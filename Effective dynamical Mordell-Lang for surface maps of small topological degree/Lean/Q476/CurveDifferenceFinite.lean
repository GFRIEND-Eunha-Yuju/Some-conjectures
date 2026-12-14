import Q476.CurveDifferenceFormula
import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-! At a place where two finite points specialize to distinct points, the
secant computing their difference specializes to the required secant or
tangent. Subtracting the two equations gives a second denominator and
avoids division by 2. -/

namespace Q476.CurveDifferenceFinite

open AlgebraicCurve WeierstrassCurve CurveDifferenceFormula

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [DecidableEq F]

private theorem slope_mul_y_difference {W : Affine F} {xP yP xQ yQ : F}
    (hP : W.Equation xP yP) (hQ : W.Equation xQ yQ) (hne : xP ≠ xQ) :
    W.slope xQ xP yQ (W.negY xP yP) * (yQ - yP) =
      xQ ^ 2 + xQ * xP + xP ^ 2 + W.a₂ * (xQ + xP) + W.a₄ - W.a₁ * yQ := by
  rw [Affine.equation_iff] at hP hQ
  rw [Affine.slope_of_X_ne hne.symm, Affine.negY]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne.symm)
  rw [mul_right_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
  linear_combination hQ - hP

omit [DecidableEq F] in
private theorem value_div {v : Place K F} {f g : F} {a b : K}
    (hf : v.HasValue f a) (hg : v.HasValue g b) (hb : b ≠ 0) :
    v.HasValue (f / g) (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hf.mul (hg.inv hb)

section

variable [DecidableEq K]

theorem slope_hasValue (W : WeierstrassCurve K) {xP yP xQ yQ : F}
    (hP : (W.baseChange F).toAffine.Equation xP yP)
    (hQ : (W.baseChange F).toAffine.Equation xQ yQ) (hne : xP ≠ xQ)
    {v : Place K F} {pX pY qX qY : K}
    (hxP : v.HasValue xP pX) (hyP : v.HasValue yP pY)
    (hxQ : v.HasValue xQ qX) (hyQ : v.HasValue yQ qY)
    (hsep : pX ≠ qX ∨ pY ≠ qY) :
    v.HasValue ((W.baseChange F).toAffine.slope xQ xP yQ
      ((W.baseChange F).toAffine.negY xP yP))
      (W.toAffine.slope qX pX qY (W.toAffine.negY pX pY)) := by
  by_cases hx : pX = qX
  · have hy := hsep.resolve_left (not_not.mpr hx)
    have hden := hyQ.sub hyP
    have hd : qY - pY ≠ 0 := sub_ne_zero.mpr hy.symm
    have hs := slope_mul_y_difference hP hQ hne
    rw [← eq_div_iff (hden.ne_zero hd)] at hs
    have hneg : qY ≠ W.toAffine.negY pX (W.toAffine.negY pX pY) := by
      rw [Affine.negY_negY]
      exact hy.symm
    have hnum := (((((hxQ.pow 2).add (hxQ.mul hxP)).add (hxP.pow 2)).add
      ((v.hasValue_algebraMap W.a₂).mul (hxQ.add hxP))).add
      (v.hasValue_algebraMap W.a₄)).sub ((v.hasValue_algebraMap W.a₁).mul hyQ)
    have he : qX ^ 2 + qX * pX + pX ^ 2 + W.a₂ * (qX + pX) + W.a₄ - W.a₁ * qY =
        3 * qX ^ 2 + 2 * W.a₂ * qX + W.a₄ - W.a₁ * qY := by
      rw [hx]
      ring
    rw [he] at hnum
    have hsl : v.HasValue ((W.baseChange F).toAffine.slope xQ xP yQ
        ((W.baseChange F).toAffine.negY xP yP))
        ((3 * qX ^ 2 + 2 * W.a₂ * qX + W.a₄ - W.a₁ * qY) / (qY - pY)) := by
      rw [hs]
      exact value_div hnum hden hd
    have hzero := hsl.mul (hxQ.sub hxP)
    rw [Affine.slope_of_X_ne hne.symm, div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm),
      hx, sub_self, mul_zero] at hzero
    have hvalue : v.HasValue (yQ - (W.baseChange F).toAffine.negY xP yP)
        (qY - W.toAffine.negY pX pY) :=
      hyQ.sub ((hyP.neg.sub ((v.hasValue_algebraMap W.a₁).mul hxP)).sub (v.hasValue_algebraMap W.a₃))
    have hopposite : qY = W.toAffine.negY pX pY := sub_eq_zero.mp (hvalue.unique hzero)
    have hdenom : W.toAffine.negY qX qY = pY := by
      rw [← hx, hopposite, Affine.negY_negY]
    rw [Affine.slope_of_Y_ne hx.symm hneg, hdenom]
    exact hsl
  · rw [Affine.slope_of_X_ne hne.symm, Affine.slope_of_X_ne (Ne.symm hx), Affine.negY,
      Affine.negY]
    exact value_div (hyQ.sub ((hyP.neg.sub ((v.hasValue_algebraMap W.a₁).mul hxP)).sub
      (v.hasValue_algebraMap W.a₃))) (hxQ.sub hxP) (sub_ne_zero.mpr (Ne.symm hx))

theorem xDiff_hasValue (W : WeierstrassCurve K) {xP yP xQ yQ : F}
    (hP : (W.baseChange F).toAffine.Equation xP yP)
    (hQ : (W.baseChange F).toAffine.Equation xQ yQ) (hne : xP ≠ xQ)
    {v : Place K F} {pX pY qX qY : K}
    (hxP : v.HasValue xP pX) (hyP : v.HasValue yP pY)
    (hxQ : v.HasValue xQ qX) (hyQ : v.HasValue yQ qY)
    (hsep : pX ≠ qX ∨ pY ≠ qY) :
    v.HasValue (xDiff (W.baseChange F).toAffine xP yP xQ yQ)
      (xDiff W.toAffine pX pY qX qY) := by
  have hs := slope_hasValue W hP hQ hne hxP hyP hxQ hyQ hsep
  exact ((((hs.pow 2).add ((v.hasValue_algebraMap W.a₁).mul hs)).sub
    (v.hasValue_algebraMap W.a₂)).sub hxQ).sub hxP

theorem yDiff_hasValue (W : WeierstrassCurve K) {xP yP xQ yQ : F}
    (hP : (W.baseChange F).toAffine.Equation xP yP)
    (hQ : (W.baseChange F).toAffine.Equation xQ yQ) (hne : xP ≠ xQ)
    {v : Place K F} {pX pY qX qY : K}
    (hxP : v.HasValue xP pX) (hyP : v.HasValue yP pY)
    (hxQ : v.HasValue xQ qX) (hyQ : v.HasValue yQ qY)
    (hsep : pX ≠ qX ∨ pY ≠ qY) :
    v.HasValue ((W.baseChange F).toAffine.addY xQ xP yQ
      ((W.baseChange F).toAffine.slope xQ xP yQ ((W.baseChange F).toAffine.negY xP yP)))
      (W.toAffine.addY qX pX qY (W.toAffine.slope qX pX qY (W.toAffine.negY pX pY))) := by
  have hs := slope_hasValue W hP hQ hne hxP hyP hxQ hyQ hsep
  have hx := xDiff_hasValue W hP hQ hne hxP hyP hxQ hyQ hsep
  have hy := (hs.mul (hx.sub hxQ)).add hyQ
  exact (hy.neg.sub ((v.hasValue_algebraMap W.a₁).mul hx)).sub (v.hasValue_algebraMap W.a₃)

end

theorem xDiff_mem (W : WeierstrassCurve K) {xP yP xQ yQ : F}
    (hP : (W.baseChange F).toAffine.Equation xP yP)
    (hQ : (W.baseChange F).toAffine.Equation xQ yQ) (hne : xP ≠ xQ)
    {v : Place K F} {pX pY qX qY : K}
    (hxP : v.HasValue xP pX) (hyP : v.HasValue yP pY)
    (hxQ : v.HasValue xQ qX) (hyQ : v.HasValue yQ qY)
    (hsep : pX ≠ qX ∨ pY ≠ qY) :
    xDiff (W.baseChange F).toAffine xP yP xQ yQ ∈ v.toValuationSubring := by
  classical
  exact (xDiff_hasValue W hP hQ hne hxP hyP hxQ hyQ hsep).mem

end Q476.CurveDifferenceFinite
