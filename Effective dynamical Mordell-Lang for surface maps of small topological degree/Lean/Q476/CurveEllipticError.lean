import Q476.CurveEllipticErrorTable
import Q476.CurveEllipticErrorBound
import Q476.CurveBivariateHeight
import Q476.CurveEllipticEscape

/-! An integer error for the elliptic translation test. The two tables
use the same absolute logarithmic height code as the orbit points. -/

namespace Q476.CurveEllipticError

open Height WeierstrassCurve

variable {K L : Type*} [Field K] [Field L] [DecidableEq L]

def error (code : L → ℕ) (W : WeierstrassCurve L) : ℕ :=
  5 + cost code (forward W) + cost code (recovery W)

private theorem combine (w a b u v : ℝ) (hw : 0 < w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a ≤ u * w) (hb : b ≤ v * w) :
    3 * (w * Real.log 2) + max a (w * Real.log 3 + b) ≤ (5 + u + v) * w := by
  have two := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hw.le
  have three := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)) hw.le
  rcases le_total a (w * Real.log 3 + b) with h | h
  · rw [max_eq_right h]
    linarith only [hb, two, three, mul_nonneg hu hw.le]
  · rw [max_eq_left h]
    linarith only [ha, two, hw, mul_nonneg hv hw.le]

theorem error_bound [NumberField K] (code : L → ℕ) (f : K →+* L)
    (estimate : ∀ x, logHeight₁ x ≤ (code (f x) : ℝ) * totalWeight K)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    CurveParallelogram.error W.toAffine ≤ (error code (W.map f) : ℝ) * totalWeight K := by
  have pos : (0 : ℝ) < totalWeight K := by exact_mod_cast NumberField.totalWeight_pos K
  have upper := cost_bound code f estimate (addSubMap W) (forward (W.map f))
    (forward_eq W f) (CurveBivariateHeight.height_coeff _)
  have lower := cost_bound code f estimate
    (fun ij : Fin 3 × Fin 3 => MvPolynomial.C (↑W.Δ'⁻¹ : K) * addSubMapCoeff W ij)
    (recovery (W.map f)) (recovery_eq W f) (CurveBivariateHeight.height_coeff _)
  unfold CurveParallelogram.error CurveAddSubBound.bound error
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_add]
  rw [Real.log_mul (by positivity : (3 : ℝ) ^ totalWeight K ≠ 0)
    (zero_lt_one.trans_le (le_max_right _ _)).ne', Real.log_pow]
  exact combine _ _ _ _ _ pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) upper lower

theorem accurate [Algebra ℚ L] (code : L → ℕ)
    (precise : ∀ (E : IntermediateField ℚ L) (finite : FiniteDimensional ℚ E),
      let _ : NumberField E := CurveFieldDescent.numberField E finite
      ∀ x : E, logHeight₁ x / (totalWeight E : ℝ) ≤ (code (x : L) : ℝ) ∧
        (code (x : L) : ℝ) ≤ logHeight₁ x / (totalWeight E : ℝ) + 4) :
    CurveEllipticEscape.Accurate code (error code) := by
  intro E finite
  let _ : NumberField E := CurveFieldDescent.numberField E finite
  have pos : (0 : ℝ) < totalWeight E := by exact_mod_cast NumberField.totalWeight_pos E
  refine ⟨(totalWeight E : ℝ)⁻¹, inv_pos.mpr pos, ?_, ?_⟩
  · intro x
    rw [inv_mul_eq_div]
    exact precise E finite x
  · intro W smooth
    rw [inv_mul_eq_div, div_le_iff₀ pos]
    exact error_bound code (algebraMap E L)
      (fun x => (div_le_iff₀ pos).mp (precise E finite x).1) W

end Q476.CurveEllipticError
