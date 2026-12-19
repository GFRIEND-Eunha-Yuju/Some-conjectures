import IntEnum

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

variable {E : IntermediateField ℚ ℂ} [NumberField E]

noncomputable def intAction (σ : 𝓞 E →+* 𝓞 E) (d : ℕ) :
    (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) →+* (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) :=
  Ideal.quotientMap (Ideal.span {(d : 𝓞 E)}) σ (by
    intro x hx
    change σ x ∈ Ideal.span {(d : 𝓞 E)}
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

@[simp] theorem intAction_mk (σ : 𝓞 E →+* 𝓞 E) (d : ℕ) (x : 𝓞 E) :
    intAction σ d (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) x) =
      Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) (σ x) := rfl

@[effect] theorem can_intAction :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      INPUT σ : 𝓞 E →+* 𝓞 E, INPUT d : ℕ, getE (intAction σ d)) := by
  eff_intro E _ σ d
  unfold intAction
  eff

#print axioms intAction_mk
#print axioms can_intAction

end Q478.External
