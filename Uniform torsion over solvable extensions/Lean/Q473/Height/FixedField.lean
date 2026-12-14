import Mathlib

/-!
# The relative charge for the identity extension

This is the expression in OAI's FieldTerms.lean at the identity extension.
The two Lean developments use different toolchain versions.
-/

open NumberField IsDedekindDomain

namespace Q473.Height

variable (k : Type) [Field k] [NumberField k]

theorem fixed_field_degree : Module.finrank k k ≤ 1 :=
  le_of_eq (CommSemiring.finrank_self k)

theorem fixed_field_ramification (v : HeightOneSpectrum (𝓞 k)) :
    v.asIdeal.ramificationIdx (𝓞 k) = 1 :=
  Ideal.ramificationIdx_eq_one v.asIdeal (𝓞 k)

noncomputable def fixedFieldCharge : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 k),
    ((v.asIdeal.ramificationIdx (𝓞 k) : ℝ) - 1) * Real.log v.asIdeal.absNorm)
    / Module.finrank ℚ k

theorem fixed_field_charge_zero : fixedFieldCharge k = 0 := by
  unfold fixedFieldCharge
  simp [fixed_field_ramification k]

end Q473.Height
