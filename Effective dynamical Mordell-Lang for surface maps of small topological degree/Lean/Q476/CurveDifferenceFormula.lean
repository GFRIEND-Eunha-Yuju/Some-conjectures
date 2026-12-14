import Mathlib

/-! Denominator-free formulae for the difference of two affine points
on a general Weierstrass equation. -/

namespace Q476.CurveDifferenceFormula

open WeierstrassCurve

variable {F : Type*} [Field F] {W : Affine F} {xP yP xQ yQ : F}

def Y (W : Affine F) (x y : F) : F :=
  2 * y + W.a₁ * x + W.a₃

theorem Y_sq {x y : F} (h : W.Equation x y) :
    Y W x y ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  rw [Affine.equation_iff] at h
  unfold Y b₂ b₄ b₆
  linear_combination 4 * h

variable [DecidableEq F]

/-- The affine abscissa of Q - P when the two abscissae differ. -/
def xDiff (W : Affine F) (xP yP xQ yQ : F) : F :=
  W.addX xQ xP (W.slope xQ xP yQ (W.negY xP yP))

theorem slope_mul_subX (hne : xP ≠ xQ) :
    (2 * W.slope xQ xP yQ (W.negY xP yP) + W.a₁) * (xQ - xP) =
      Y W xQ yQ + Y W xP yP := by
  rw [Affine.slope_of_X_ne hne.symm, add_mul, mul_assoc,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
  unfold Y Affine.negY
  ring

/-- This identity also holds when the difference of the two ordinates
after completing the square vanishes. -/
theorem slope_mul_subY (hP : W.Equation xP yP) (hQ : W.Equation xQ yQ)
    (hne : xP ≠ xQ) :
    (2 * W.slope xQ xP yQ (W.negY xP yP) + W.a₁) * (Y W xQ yQ - Y W xP yP) =
      4 * (xQ ^ 2 + xQ * xP + xP ^ 2) + W.b₂ * (xQ + xP) + 2 * W.b₄ := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne.symm)
  rw [mul_right_comm _ _ (xQ - xP), slope_mul_subX hne]
  linear_combination Y_sq hQ - Y_sq hP

theorem xDiff_mul_sq (hP : W.Equation xP yP) (hQ : W.Equation xQ yQ)
    (hne : xP ≠ xQ) :
    4 * xDiff W xP yP xQ yQ * (xQ - xP) ^ 2 =
      4 * xP * xQ * (xP + xQ) + 2 * W.b₂ * xP * xQ +
        2 * W.b₄ * (xP + xQ) + 2 * W.b₆ + 2 * Y W xP yP * Y W xQ yQ := by
  have h4 : 4 * xDiff W xP yP xQ yQ =
      (2 * W.slope xQ xP yQ (W.negY xP yP) + W.a₁) ^ 2 -
      (W.b₂ + 4 * (xP + xQ)) := by
    unfold xDiff Affine.addX b₂
    ring
  rw [h4, sub_mul, ← mul_pow, slope_mul_subX hne]
  linear_combination Y_sq hP + Y_sq hQ

theorem xDiff_eq_of_sub_some {x y : F}
    {hP : W.Nonsingular xP yP} {hQ : W.Nonsingular xQ yQ} {h : W.Nonsingular x y}
    (hne : xP ≠ xQ)
    (he : Affine.Point.some _ _ hQ - Affine.Point.some _ _ hP = .some x y h) :
    xDiff W xP yP xQ yQ = x := by
  rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hne.symm,
    Affine.Point.some.injEq] at he
  exact he.1

end Q476.CurveDifferenceFormula
