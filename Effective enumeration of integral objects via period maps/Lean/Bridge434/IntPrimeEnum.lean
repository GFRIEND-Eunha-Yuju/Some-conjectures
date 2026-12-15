import IntPrimeTest

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

theorem can_int_prime_enum :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], nfData E ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d),
      finData {P : (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) → Prop // intPrimeTest P}) := by
  eff_intro E _ h d hd
  eff_have hf : finData (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)})
  · eff_apply can_intRing_quot_finData E d hd <;> eff
  eff_have ht : getE (fun P : (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) → Prop => intPrimeTest P)
  · eff_intro P
    eff_apply can_intPrimeTest (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) <;> eff
  eff

#print axioms can_int_prime_enum

end Q478.External
