import Q478.ArithDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace Q478.Arith

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- For a point rational over the ground field, use its descent to the
bottom intermediate field in the minimality clause of FieldOfDefinition. -/
theorem minimal_field_eq_bot (F : IntermediateField K E)
    (descends : IntermediateField K E → Prop)
    (minimal : ∀ L, descends L → F ≤ L) (rational : descends ⊥) : F = ⊥ :=
  le_antisymm (minimal ⊥ rational) bot_le

theorem minimal_field_degree (F : IntermediateField K E)
    (descends : IntermediateField K E → Prop)
    (minimal : ∀ L, descends L → F ≤ L) (rational : descends ⊥) :
    Module.finrank K F = 1 :=
  IntermediateField.finrank_eq_one_iff.mpr (minimal_field_eq_bot F descends minimal rational)

theorem cancel_minimal_height [NumberField K] (F : IntermediateField K E)
    [NumberField F] [Module.Finite K F] (descends : IntermediateField K E → Prop)
    (minimal : ∀ L, descends L → F ≤ L) (rational : descends ⊥) (height : ℝ)
    (h : height ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + height +
      (prescribedConstant (NumberField.discr K) : ℝ)) : False :=
  cancel_degree_height K F (minimal_field_degree F descends minimal rational).le height h

end Q478.Arith
