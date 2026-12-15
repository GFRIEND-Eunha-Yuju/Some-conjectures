import Q478.ArithMinimal
import Q478.ArithOutput

namespace Q478.Arith

/-- Pointwise specialization of the discriminant and truncated count terms.
The intermediate field is minimal for descent, and the rational point has a
descent to the bottom field. The only lift along the identity is the point. -/
theorem specialize_correct {K E : Type} [Field K] [NumberField K]
    [Field E] [Algebra K E] (F : IntermediateField K E)
    [NumberField F] [Module.Finite K F] (descends : IntermediateField K E → Prop)
    (minimal : ∀ L, descends L → F ≤ L) (rational : descends ⊥)
    {X Place : Type*} (x : X) (height : X → ℝ) (C : ℤ)
    (hit : Place → Prop) [DecidablePred hit] (noHit : ∀ w, ¬ hit w)
    (weight : Place → ℝ)
    (correct : Module.finrank K F ≤ 1 →
      ∀ y, id y = x → height y ≤
        (∑ᶠ w, if hit w then weight w else 0) / Module.finrank ℚ F +
        Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F +
        ((1 : ℚ) : ℝ) * height y + (C : ℝ)) :
    height x ≤ 0 + Real.log |(NumberField.discr K : ℝ)| / Module.finrank ℚ K +
      1 * height x + (C : ℝ) := by
  have hdeg := minimal_field_degree F descends minimal rational
  have h := correct hdeg.le x rfl
  have hrank : Module.finrank ℚ F = Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K F, hdeg, mul_one]
  rw [unit_contact_count hit noHit weight, hrank,
    ← discr_eq_of_degree_le_one K F hdeg.le, Rat.cast_one] at h
  exact h

end Q478.Arith
