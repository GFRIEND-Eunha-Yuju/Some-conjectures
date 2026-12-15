import FrameDiscr
import HermiteCommon
import BadPrimeJoint

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1200000

theorem joint_contains (E : IntermediateField ℚ ℂ) [NumberField E]
    (α : E) (c : Coeff) (hc : c.Represents α) (values : List Coeff)
    (n : ℕ) (hn : 0 < n) :
    E ≤ commonField (badPrimeJointBound ([(c,values)],0)) (n * Module.finrank ℚ E) := by
  refine lift_le_common E E le_rfl _ _ ?_ ?_ (fun _ _ _ => rfl)
  · simpa only [one_mul] using Nat.mul_le_mul_right (Module.finrank ℚ E) (show 1 ≤ n from hn)
  · apply (coded_discr α c hc).trans
    simp only [badPrimeJointBound, badPrimeListBound, List.foldr_cons, List.foldr_nil, badBound]
    omega

#print axioms joint_contains
end Q478.External
