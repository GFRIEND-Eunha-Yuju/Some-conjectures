import HermiteUniform
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

open NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External

set_option synthInstance.maxSize 1200
set_option maxHeartbeats 2800000

theorem place_e_of_ramification_one (K L : IntermediateField ℚ ℂ)
    [NumberField K] [NumberField L] (incl : K ≤ L)
    (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    (h : letI : Algebra K L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
         (finPlace L ι).asIdeal.ramificationIdx (𝓞 K) = 1) :
    (finPlace L ι).e = (finPlace K ι).e := by
  letI : Algebra K L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  have hrel : (finPlace L ι).relE (IntermediateField.inclusion incl).toRingHom = 1 := h
  rw [FinPlace.e_eq (comap_finPlace ι incl), hrel, mul_one]

#print axioms place_e_of_ramification_one
end Q478.External
