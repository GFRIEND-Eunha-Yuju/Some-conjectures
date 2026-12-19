import IntEnum

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1000

noncomputable def intRingAut {E : IntermediateField ℚ ℂ} (σ : E →ₐ[ℚ] E) :
    𝓞 E →+* 𝓞 E :=
  NumberField.RingOfIntegers.mapRingHom σ.toRingHom

@[simp] theorem intRingAut_apply {E : IntermediateField ℚ ℂ}
    (σ : E →ₐ[ℚ] E) (x : 𝓞 E) :
    (intRingAut σ x : E) = σ (x : E) := rfl

@[effect] theorem can_intRingAut :
    Can (ALL (E : IntermediateField ℚ ℂ) (σ : E →ₐ[ℚ] E),
      getE (⇑σ) ⟶ₑ getE (⇑(intRingAut σ))) := by
  eff_intro E σ h x
  eff_change getE (σ (x : E))
  eff

#print axioms intRingAut_apply
#print axioms can_intRingAut

end Q478.External
