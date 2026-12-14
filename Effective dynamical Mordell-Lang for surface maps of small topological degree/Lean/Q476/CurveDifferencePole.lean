import Q476.CurveDifferenceFormula
import Nyll.AlgebraicCurves.Places.Basic

/-! The abscissa of a difference is integral at a place where exactly one
of the two points is infinite. -/

namespace Q476.CurveDifferencePole

open AlgebraicCurve CurveDifferenceFormula

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A regular summand cannot cancel the double pole. -/
private theorem ord_sub (v : Place K F) {x t : F}
    (ox : v.ord x = -2) (ht : t ∈ v.toValuationSubring) :
    v.ord (x - t) = -2 := by
  have nx : x ≠ 0 := by
    intro h
    rw [h, v.ord_zero] at ox
    omega
  rw [sub_eq_add_neg]
  by_cases h : -t = 0
  · rwa [h, add_zero]
  have lower := v.ord_nonneg_of_mem (neg_mem ht)
  exact (v.ord_add_eq_of_lt nx h (by omega)).trans ox

variable [CharZero K]

private theorem regular (v : Place K F) (W : WeierstrassCurve K) {x y t u z : F}
    (hne : x ≠ t) (ox : v.ord x = -2) (oy : v.ord y = -3)
    (ht : t ∈ v.toValuationSubring) (hu : u ∈ v.toValuationSubring)
    (formula : 4 * z * (x - t) ^ 2 =
      4 * x * t * (x + t) + 2 * (W.baseChange F).b₂ * x * t +
        2 * (W.baseChange F).b₄ * (x + t) + 2 * (W.baseChange F).b₆ +
        2 * Y (W.baseChange F).toAffine x y * Y (W.baseChange F).toAffine t u) :
    z ∈ v.toValuationSubring := by
  let d := (x - t)⁻¹
  have nd : d ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hne)
  have od : v.ord d = 2 := by
    unfold d
    rw [v.ord_inv, ord_sub v ox ht]
    norm_num
  have md : d ∈ v.toValuationSubring :=
    v.mem_toValuationSubring_of_ord_nonneg (by omega)
  have nx : x ≠ 0 := by
    intro h
    rw [h, v.ord_zero] at ox
    omega
  have ny : y ≠ 0 := by
    intro h
    rw [h, v.ord_zero] at oy
    omega
  have mx : x * d ∈ v.toValuationSubring := by
    apply v.mem_toValuationSubring_of_ord_nonneg
    rw [v.ord_mul nx nd, ox, od]
    norm_num
  have my : y * d * d ∈ v.toValuationSubring := by
    apply v.mem_toValuationSubring_of_ord_nonneg
    rw [v.ord_mul (mul_ne_zero ny nd) nd, v.ord_mul ny nd, oy, od]
    norm_num
  have two : (2 : F) ∈ v.toValuationSubring := by simp
  have four : (4 : F) ∈ v.toValuationSubring := by simp
  have invFour : (4 : F)⁻¹ ∈ v.toValuationSubring := by
    apply v.mem_toValuationSubring_of_ord_nonneg
    have h : v.ord (4 : F) = 0 := by simpa only [Nat.cast_ofNat] using v.ord_natCast 4
    exact le_of_eq (by rw [v.ord_inv, h, neg_zero])
  have nzFour : (4 : F) ≠ 0 := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    norm_num
  have mb₂ : (W.baseChange F).b₂ ∈ v.toValuationSubring := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact v.algebraMap_mem' _
  have mb₄ : (W.baseChange F).b₄ ∈ v.toValuationSubring := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₄]
    exact v.algebraMap_mem' _
  have mb₆ : (W.baseChange F).b₆ ∈ v.toValuationSubring := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₆]
    exact v.algebraMap_mem' _
  have scaled : Y (W.baseChange F).toAffine x y * d ^ 2 ∈ v.toValuationSubring := by
    have h : Y (W.baseChange F).toAffine x y * d ^ 2 =
        2 * (y * d * d) + (W.baseChange F).a₁ * (x * d) * d +
          (W.baseChange F).a₃ * d * d := by
      unfold Y
      ring
    rw [h]
    exact add_mem (add_mem (mul_mem two my)
      (mul_mem (mul_mem (v.algebraMap_mem' W.a₁) mx) md))
      (mul_mem (mul_mem (v.algebraMap_mem' W.a₃) md) md)
  have finite : Y (W.baseChange F).toAffine t u ∈ v.toValuationSubring :=
    add_mem (add_mem (mul_mem two hu) (mul_mem (v.algebraMap_mem' W.a₁) ht))
      (v.algebraMap_mem' W.a₃)
  have total := add_mem mx (mul_mem ht md)
  have product : 4 * z ∈ v.toValuationSubring := by
    have cancel : (x - t) * d = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hne)
    have normalized : 4 * z =
        4 * (x * d) * t * (x * d + t * d) +
        2 * (W.baseChange F).b₂ * (x * d) * (t * d) +
        2 * (W.baseChange F).b₄ * (x * d + t * d) * d +
        2 * (W.baseChange F).b₆ * d * d +
        2 * (Y (W.baseChange F).toAffine x y * d ^ 2) * Y (W.baseChange F).toAffine t u := by
      calc
        4 * z = 4 * z * (x - t) ^ 2 * d ^ 2 := by
          rw [mul_assoc (4 * z), ← mul_pow, cancel, one_pow, mul_one]
        _ = _ := by rw [formula]; ring
    rw [normalized]
    exact add_mem (add_mem (add_mem (add_mem
      (mul_mem (mul_mem (mul_mem four mx) ht) total)
      (mul_mem (mul_mem (mul_mem two mb₂) mx) (mul_mem ht md)))
      (mul_mem (mul_mem (mul_mem two mb₄) total) md))
      (mul_mem (mul_mem (mul_mem two mb₆) md) md))
      (mul_mem (mul_mem two scaled) finite)
  have result := mul_mem invFour product
  rwa [inv_mul_cancel_left₀ nzFour] at result

variable [DecidableEq F]

theorem left (v : Place K F) (W : WeierstrassCurve K) {xP yP xQ yQ : F}
    (hP : (W.baseChange F).toAffine.Equation xP yP)
    (hQ : (W.baseChange F).toAffine.Equation xQ yQ) (hne : xP ≠ xQ)
    (ox : v.ord xP = -2) (oy : v.ord yP = -3)
    (hx : xQ ∈ v.toValuationSubring) (hy : yQ ∈ v.toValuationSubring) :
    xDiff (W.baseChange F).toAffine xP yP xQ yQ ∈ v.toValuationSubring := by
  apply regular v W hne ox oy hx hy
  rw [← neg_sub xQ xP, neg_sq]
  exact xDiff_mul_sq hP hQ hne

theorem right (v : Place K F) (W : WeierstrassCurve K) {xP yP xQ yQ : F}
    (hP : (W.baseChange F).toAffine.Equation xP yP)
    (hQ : (W.baseChange F).toAffine.Equation xQ yQ) (hne : xP ≠ xQ)
    (ox : v.ord xQ = -2) (oy : v.ord yQ = -3)
    (hx : xP ∈ v.toValuationSubring) (hy : yP ∈ v.toValuationSubring) :
    xDiff (W.baseChange F).toAffine xP yP xQ yQ ∈ v.toValuationSubring := by
  apply regular v W hne.symm ox oy hx hy
  rw [xDiff_mul_sq hP hQ hne]
  ring

end Q476.CurveDifferencePole
