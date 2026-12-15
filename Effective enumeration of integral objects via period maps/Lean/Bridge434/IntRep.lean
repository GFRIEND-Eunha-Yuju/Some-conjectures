import AlgebraicOracle
import OAI.NumberTheory.Transcendence.Eff.Algebraic
import OAI.NumberTheory.Transcendence.Eff.Quot

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External
noncomputable section

attribute [local instance] enum_algebraic

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1000

@[effect] theorem can_nf_fieldOps_478 :
    Can (ALL K : IntermediateField ℚ ℂ, fieldOps K ∧ₑ decEqE K) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  exact can_exact_fieldOps_complex

instance (priority := low) intRing_rep (E : IntermediateField ℚ ℂ) : ERep (𝓞 E) :=
  inferInstanceAs (ERep (Subtype (fun x : E => IsIntegral ℤ x)))

@[effect] theorem intRing_coe :
    Can (ALL E : IntermediateField ℚ ℂ, INPUT x : 𝓞 E, getE (x : E)) := by
  eff_intro E x
  eff_change getE x
  eff

@[effect] theorem intRing_zero :
    Can (ALL E : IntermediateField ℚ ℂ, getE (0 : 𝓞 E)) := by
  eff_intro E
  eff_change getE (0 : E)
  eff

@[effect] theorem intRing_one :
    Can (ALL E : IntermediateField ℚ ℂ, getE (1 : 𝓞 E)) := by
  eff_intro E
  eff_change getE (1 : E)
  eff

@[effect] theorem intRing_neg :
    Can (ALL E : IntermediateField ℚ ℂ, getE (fun x : 𝓞 E => -x)) := by
  eff_intro E x
  eff_change getE (-(x : E))
  eff

@[effect] theorem intRing_add :
    Can (ALL E : IntermediateField ℚ ℂ, getE (fun x y : 𝓞 E => x + y)) := by
  eff_intro E x y
  eff_change getE ((x : E) + (y : E))
  eff

@[effect] theorem intRing_mul :
    Can (ALL E : IntermediateField ℚ ℂ, getE (fun x y : 𝓞 E => x * y)) := by
  eff_intro E x y
  eff_change getE ((x : E) * (y : E))
  eff

@[effect] theorem intRing_ops :
    Can (ALL E : IntermediateField ℚ ℂ, ringOps (𝓞 E)) := by
  eff

@[effect] theorem intRing_decEq :
    Can (ALL E : IntermediateField ℚ ℂ, decEqE (𝓞 E)) := by
  eff_intro E x y
  rw [show (x = y) ↔ (x : E) = (y : E) from ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩]
  eff

@[effect] theorem intRing_mk :
    Can (ALL E : IntermediateField ℚ ℂ, INPUT x : E,
      ALL h : IsIntegral ℤ x, getE (⟨x, h⟩ : 𝓞 E)) := by
  eff_intro E x h
  eff_change getE x
  eff

#print axioms intRing_coe
#print axioms intRing_ops
#print axioms intRing_decEq
#print axioms intRing_mk

end
end Q478.External


