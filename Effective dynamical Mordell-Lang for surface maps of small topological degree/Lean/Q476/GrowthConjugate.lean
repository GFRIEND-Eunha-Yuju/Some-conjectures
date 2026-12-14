import Mathlib

/-! Algebraicity of the two real coordinates of a number field embedding. -/

namespace Q476.Growth

open scoped ComplexConjugate

theorem algebraic_parts {K : Type*} [Field K] [NumberField K] (e : K →+* ℂ) (y : K) :
    IsAlgebraic ℚ (e y).re ∧ IsAlgebraic ℚ (e y).im := by
  have image (f : K →+* ℂ) : IsAlgebraic ℚ (f y) :=
    (IsAlgebraic.of_finite ℚ y).ringHom_of_comp_eq (RingHom.id ℚ) f
      (fun _ _ h => h) (Subsingleton.elim _ _)
  have conjugate : IsAlgebraic ℚ (conj (e y)) :=
    image ((conj : ℂ →+* ℂ).comp e)
  have two : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
  have imaginary_unit : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  have descend (x : ℝ) : IsAlgebraic ℚ (x : ℂ) → IsAlgebraic ℚ x :=
    (isAlgebraic_algebraMap_iff (R := ℚ) (a := x) (algebraMap ℝ ℂ).injective).mp
  constructor
  · apply descend
    rw [Complex.re_eq_add_conj, div_eq_mul_inv]
    exact ((image e).add conjugate).mul two.inv
  · apply descend
    rw [Complex.im_eq_sub_conj, div_eq_mul_inv]
    exact ((image e).sub conjugate).mul (two.mul imaginary_unit).inv

end Q476.Growth
