import BadPrimeJoint

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1200000

theorem can_field_bound :
    Can (INPUT c : Coeff, INPUT values : List Coeff,
      getE (badPrimeJointBound ([(c, values)], 0))) := by
  have hb := eff_iff_computable.mpr badPrimeJointBound_computable
  eff

#print axioms can_field_bound

end Q478.External
