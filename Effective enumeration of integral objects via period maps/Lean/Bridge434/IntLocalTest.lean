import IntEnum

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

theorem can_int_local_test :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      nfData E ⟶ₑ INPUT d : ℕ, ALL (_ : 0 < d), INPUT a : 𝓞 E,
      ALL w : Ideal (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}),
      (INPUT t : 𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}, getE (t ∈ w)) ⟶ₑ
      getE (∃ t : 𝓞 E ⧸ Ideal.span {(d : 𝓞 E)},
        t ∉ w ∧ t * Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) a = 0)) := by
  eff_intro E _ h d hd a w hw
  eff_have hf : finData (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)})
  · eff_apply can_intRing_quot_finData E d hd <;> eff
  eff_have he : decEqE (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)})
  · eff_apply can_intRing_quot_decEq E d hd <;> eff
  eff

#print axioms can_int_local_test

end Q478.External
