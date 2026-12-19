import IntDec
import IntRep
import IntDvd
import OAI.NumberTheory.Transcendence.Eff.Galois

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1000

@[effect] theorem can_intRing_enum :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      nfData E ⟶ₑ enumerate (𝓞 E)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro E _ h
  eff_change enumerate (Subtype (fun x : E => IsIntegral ℤ x))
  eff_apply can_enum_subtype E (fun x : E => IsIntegral ℤ x)
  · eff_apply can_enumerate_coeff E
    eff
  · eff_intro x
    eff_apply can_semi_of_decide
    eff

theorem can_intRing_mem :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      INPUT d : ℕ, ALL (_ : 0 < d), INPUT x : 𝓞 E,
      getE (x ∈ Ideal.span {(d : 𝓞 E)})) := by
  letI := enum_algebraic
  eff_intro E _ d hd x
  rw [integer_mem_iff d hd]
  eff_apply can_isIntegral_integer E ((x : E) / (d : E))
  eff

theorem can_intRing_quot_decEq :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      INPUT d : ℕ, ALL (_ : 0 < d),
      decEqE (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)})) := by
  eff_intro E _ d hd
  eff_apply ModQuotEff.decEq (𝓞 E) (𝓞 E) (Ideal.span {(d : 𝓞 E)})
  · eff_intro x y
    rw [sub_eq_add_neg]
    eff
  · eff_intro x
    eff_apply can_intRing_mem E d hd x <;> eff

#print axioms can_intRing_enum
#print axioms can_intRing_mem
#print axioms can_intRing_quot_decEq

end Q478.External
