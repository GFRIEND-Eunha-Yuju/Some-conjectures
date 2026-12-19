import Q478.ArithDisc
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

namespace Q478.Arith

theorem cancel_field_height (K : Type*) [Field K] [NumberField K] (height : ℝ)
    (h : height ≤ Real.log |(NumberField.discr K : ℝ)| / Module.finrank ℚ K + height +
      (prescribedConstant (NumberField.discr K) : ℝ)) : False :=
  cancel_height _ _ (NumberField.discr_ne_zero K) Module.finrank_pos height h

theorem cancel_equiv_height (K F : Type*) [Field K] [NumberField K] [Field F] [NumberField F]
    (e : F ≃ₐ[ℚ] K) (height : ℝ)
    (h : height ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + height +
      (prescribedConstant (NumberField.discr K) : ℝ)) : False := by
  rw [← NumberField.discr_eq_discr_of_algEquiv F e] at h
  exact cancel_field_height F height h

end Q478.Arith
