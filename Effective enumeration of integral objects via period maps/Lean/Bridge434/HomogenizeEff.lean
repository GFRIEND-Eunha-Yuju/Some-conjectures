import HomogenizeCode
import OAI.NumberTheory.Transcendence.Eff.External
import OAI.NumberTheory.Transcendence.Effective.StandardCode
import OAI.NumberTheory.Transcendence.Eff.ListOps

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

theorem homogenizeCode_computable :
    Computable (fun x : ℕ × Poly => homogenizeCode x.1 x.2) := by
  apply eff_iff_computable.mp
  unfold homogenizeCode homogenizeDegree
  eff

#print axioms homogenizeCode_computable

end Q478.External
