import Q476.CurveAddSubBound
import Q476.CurveSymmetricHeight

/-! A coefficient bound valid for all pairs on a Weierstrass model. -/

namespace Q476.CurveParallelogram

open Height WeierstrassCurve

variable {K : Type*} [Field K] [AdmissibleAbsValues K] [DecidableEq K]
variable (W : Affine K) [W.IsElliptic]

noncomputable def error : ℝ :=
  3 * ((totalWeight K : ℝ) * Real.log 2) + CurveAddSubBound.bound W

theorem law (P Q : W.Point) :
    |(P + Q).naiveHeight + (P - Q).naiveHeight -
      2 * (P.naiveHeight + Q.naiveHeight)| ≤ error W := by
  obtain ⟨t, ht₀, ht⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have before := abs_le.mp (CurveSymmetricHeight.sym2_bound W P Q)
  have after := abs_le.mp (CurveSymmetricHeight.sym2_bound W (P + Q) (P - Q))
  have mapHeight := CurveAddSubBound.abs_error W (P.sym2x Q)
  rw [← ht] at mapHeight
  have mapBounds := abs_le.mp mapHeight
  unfold error
  rw [abs_le]
  constructor <;> linarith only [before.1, before.2, after.1, after.2, mapBounds.1, mapBounds.2]

theorem nonneg (P : W.Point) : 0 ≤ P.naiveHeight := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  exact zero_le_logHeight₁ _

theorem double_shift (P Q : W.Point) :
    2 * P.naiveHeight - (error W + Q.naiveHeight) ≤
      ((2 : ℕ) • P + Q).naiveHeight := by
  have first := (abs_le.mp (law W P P)).1
  have second := (abs_le.mp (law W (P + P + Q) Q)).2
  have zero : (0 : W.Point).naiveHeight = 0 := by
    simp [Affine.Point.naiveHeight, Affine.Point.xRep]
  rw [sub_self, zero] at first
  rw [add_sub_cancel_right] at second
  rw [two_nsmul]
  linarith only [first, second, nonneg W (P + P + Q + Q)]

end Q476.CurveParallelogram
