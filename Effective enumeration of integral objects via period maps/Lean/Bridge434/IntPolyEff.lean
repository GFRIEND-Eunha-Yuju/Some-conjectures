import OAI.NumberTheory.Transcendence.Eff.Algebraic
import OAI.NumberTheory.Transcendence.Eff.Polynomial
import OAI.NumberTheory.Transcendence.Eff.Finite
import OAI.NumberTheory.Transcendence.Eff.Arithmetic

open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1000

@[effect] theorem can_poly_int :
    Can (INPUT p : Polynomial ℚ, getE (∀ i ∈ p.support, (p.coeff i).den = 1)) := by
  eff_intro p
  eff

#print axioms can_poly_int

end Q478.External
