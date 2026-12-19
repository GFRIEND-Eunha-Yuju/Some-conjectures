import AlgebraicOracle
import IntPoly
import IntPolyEff

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1000

@[effect] theorem can_isIntegral_integer :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      INPUT x : E, getE (IsIntegral ℤ x)) := by
  letI := enum_algebraic
  eff_intro E _ x
  rw [integral_iff_rat_minpoly]
  eff_apply can_poly_int (minpoly ℚ x)
  eff_apply can_minpoly_rat_intermediate E x
  eff

#print axioms can_isIntegral_integer

end Q478.External
