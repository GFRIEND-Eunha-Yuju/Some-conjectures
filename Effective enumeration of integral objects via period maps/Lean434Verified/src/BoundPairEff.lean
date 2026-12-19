import OAI.NumberTheory.Transcendence.Eff.External
import OAI.NumberTheory.Transcendence.Effective.StandardCode

open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000

theorem parameter_computable {Input : Type} [Primcodable Input]
    (N : Input → ℕ) (h : Computable N) :
    Computable (fun u : Input => (u, -1 - (N u : ℤ))) := by
  have hc : Computable (fun n : ℕ => -1 - (n : ℤ)) := by
    apply eff_iff_computable.mp
    eff
  exact Computable.id.pair (hc.comp h)

#print axioms parameter_computable

end Q478.External
