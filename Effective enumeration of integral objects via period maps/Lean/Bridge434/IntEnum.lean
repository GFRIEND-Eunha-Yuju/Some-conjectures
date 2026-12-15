import IntQuot
import IntFinite

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

theorem can_intRing_quot_finData :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      nfData E ⟶ₑ INPUT d : ℕ, ALL (_ : 0 < d),
      finData (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)})) := by
  letI := enum_algebraic
  eff_intro E _ h d hd
  letI := badPrime_finite E d hd
  eff_apply can_finData_of_card (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)})
    (d ^ Module.finrank ℚ E) (badPrime_card E d)
  · eff
  · eff_apply ModQuotEff.enum (𝓞 E) (𝓞 E) (Ideal.span {(d : 𝓞 E)})
    eff_apply can_intRing_enum E <;> eff
  · eff_apply can_intRing_quot_decEq E d hd <;> eff

#print axioms can_intRing_quot_finData

end Q478.External
