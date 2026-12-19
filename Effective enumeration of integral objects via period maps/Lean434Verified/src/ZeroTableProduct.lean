import IntRep
import OAI.NumberTheory.Transcendence.Eff.Algebraic
import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
import OAI.NumberTheory.Transcendence.Eff.Finsets
import OAI.NumberTheory.Transcendence.Eff.Finite

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial

namespace ZeroTable

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000

@[effect] theorem product_eff :
    Can (INPUT n : ℕ, INPUT m : ℕ, INPUT l : Fin m → Fin n → qbar,
      INPUT i : Fin m → Fin n, getE (∏ j, (X (i j) - C (l j (i j))))) := by
  eff_intro n m l i
  eff

#print axioms product_eff

end ZeroTable

