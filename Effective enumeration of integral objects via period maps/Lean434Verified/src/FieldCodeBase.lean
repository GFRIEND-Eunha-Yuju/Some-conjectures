import IntEnum
import HermiteCode
import BadPrimeJoint

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External
noncomputable section

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 300000

def fieldCodeBase (K : IntermediateField ℚ ℂ) (l : List qbar) : IntermediateField ℚ ℂ :=
  K ⊔ genField l

instance fieldCodeBase_numberField (K : IntermediateField ℚ ℂ) [NumberField K] (l : List qbar) :
    NumberField (fieldCodeBase K l) := by
  obtain ⟨k,hk⟩ := exists_genField K
  unfold fieldCodeBase
  rw [hk, ← genField_append]
  infer_instance

theorem fieldCodeBase_incl (K : IntermediateField ℚ ℂ) (l : List qbar) :
    K ≤ fieldCodeBase K l := le_sup_left

theorem fieldCodeBase_mem (K : IntermediateField ℚ ℂ) (l : List qbar) :
    ∀ x ∈ l, (x : ℂ) ∈ fieldCodeBase K l :=
  (genField_le _ l).mp le_sup_right

@[effect] theorem can_field_base :
    Can (ALL (K : IntermediateField ℚ ℂ), nfData K ⟶ₑ INPUT l : List qbar,
      nfData (fieldCodeBase K l)) := by
  eff_intro K hK l
  unfold fieldCodeBase
  eff

theorem can_field_primitive :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], nfData E ⟶ₑ
      SOME (α : E) (c : Coeff), ensureE (c.Represents α) (getE α ∧ₑ getE c)) := by
  letI := enum_algebraic
  eff_intro E _ hE
  eff_obtain α hα := can_nf_primitive E
  · eff
  eff_obtain c hc : FIND c, decodeCoeff c = minpoly ℚ α
  · eff_search
    · exact surjective_decodeCoeff _
    · eff
    · eff
  eff_use α
  eff_use c
  eff_split
  · eff_split <;> eff
  exact ⟨hc,hα⟩

#print axioms can_field_primitive
#print axioms can_field_base
end
end Q478.External
