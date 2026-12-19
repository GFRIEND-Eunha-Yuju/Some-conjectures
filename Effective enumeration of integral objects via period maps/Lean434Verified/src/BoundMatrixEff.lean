import Q478.ArithBoundCompanion
import OAI.NumberTheory.Transcendence.Eff.Basic
import OAI.NumberTheory.Transcendence.Eff.External
import OAI.NumberTheory.Transcendence.Effective.StandardCode
import OAI.NumberTheory.Transcendence.Eff.Matrix

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

/-- The matrix dimension is inferred from the decoded polynomial. Both inputs
use the external integer and natural number codes. -/
theorem companionTraceBound_computable :
    Computable (fun x : List (ℤ × ℕ) × ℕ =>
      Arith.companionTraceBound (decodeCoeff x.1) (x.2 : ℚ)) := by
  apply eff_iff_computable.mp
  unfold Arith.companionTraceBound Arith.companionTraceDet
    Arith.companionTraceMatrix Arith.companionMatrix
  eff

#print axioms companionTraceBound_computable

end Q478.External
