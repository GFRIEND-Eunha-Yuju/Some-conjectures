import FieldCodeBase
import FieldCodeBound
import FieldCodeValues
import FieldJointContain
import HermiteNormal

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 380000

def fieldCodeCommon (E : IntermediateField ℚ ℂ) (n : ℕ) (c : Coeff) (values : List Coeff) :=
  commonField (badPrimeJointBound ([(c,values)],0)) (n * Module.finrank ℚ E)

instance fieldCodeCommon_nf (E : IntermediateField ℚ ℂ) (n : ℕ) (c : Coeff) (values : List Coeff) :
    NumberField (fieldCodeCommon E n c values) := commonNumberField _ _

instance fieldCodeCommon_galois (E : IntermediateField ℚ ℂ) (n : ℕ) (c : Coeff) (values : List Coeff) :
    IsGalois ℚ (fieldCodeCommon E n c values) := common_galois _ _

theorem can_field_joint :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT l : List qbar, INPUT n : ℕ, ALL (_ : 0 < n),
      SOME (α : fieldCodeBase K l) (c : Coeff) (values : List Coeff),
        ensureE (c.Represents α ∧
          (∀ x ∈ l, ∃ v ∈ values, (x : ℂ) = ((v.eval α : fieldCodeBase K l) : ℂ)) ∧
          fieldCodeBase K l ≤ fieldCodeCommon (fieldCodeBase K l) n c values)
          (nfData (fieldCodeBase K l) ∧ₑ (getE α ∧ₑ (getE c ∧ₑ (getE values ∧ₑ
            (getE (badPrimeJointBound ([(c,values)],0)) ∧ₑ
              nfData (fieldCodeCommon (fieldCodeBase K l) n c values))))))) := by
  letI := enum_algebraic
  eff_intro K _ hK l n hn
  eff_have hE : nfData (fieldCodeBase K l)
  · eff
  eff_obtain α c hc (ha) := can_field_primitive (fieldCodeBase K l)
  · eff
  eff_obtain values hv := can_field_values (fieldCodeBase K l) α c hc l
    (fieldCodeBase_mem K l)
  · eff
  · eff
  eff_have hB : getE (badPrimeJointBound ([(c,values)],0))
  · eff_apply can_field_bound c values <;> eff
  eff_use α
  eff_use c
  eff_use values
  eff_split
  · eff_split
    · eff
    eff_split
    · eff
    eff_split
    · eff
    eff_split
    · eff
    eff_split
    · eff
    unfold fieldCodeCommon
    eff_apply common_eff (badPrimeJointBound ([(c,values)],0)) (n * Module.finrank ℚ (fieldCodeBase K l)) <;> eff
  exact ⟨hc,hv,joint_contains _ α c hc values n hn⟩

#print axioms can_field_joint
end
end Q478.External

