import HermiteCode
import JacPrimitive
import OAI.NumberTheory.Transcendence.Eff.Galois

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1500

private theorem exists_field_values (E : IntermediateField ℚ ℂ) [NumberField E]
    (α : E) (c : Coeff) (hc : c.Represents α) (l : List qbar)
    (hl : ∀ x ∈ l, (x : ℂ) ∈ E) :
    ∃ values : List Coeff,
      values.map (fun v => inclQbar E (Polynomial.aeval α (decodeCoeff v))) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨v, hv⟩ := hc.eval_surjective (⟨x, hl x (by simp)⟩ : E)
    obtain ⟨vs, hvs⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    refine ⟨v :: vs, ?_⟩
    rw [List.map_cons, hvs]
    apply congrArg (fun y => y :: xs)
    apply Subtype.ext
    change (Polynomial.aeval α v.val : E).val = (x : ℂ)
    exact congrArg (fun y : E => (y : ℂ)) ((v.eval_eq α).symm.trans hv)

theorem can_field_values :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], INPUT α : E,
      ALL (c : Coeff) (_ : c.Represents α), INPUT l : List qbar,
      ALL (_ : ∀ x ∈ l, (x : ℂ) ∈ E), FIND values : List Coeff,
        ∀ x ∈ l, ∃ v ∈ values, (x : ℂ) = ((v.eval α : E) : ℂ)) := by
  letI := enum_algebraic
  eff_intro E _ α c hc l hl
  eff_obtain values hvalues : FIND values : List Coeff,
      values.map (fun v => inclQbar E (Polynomial.aeval α (decodeCoeff v))) = l
  · eff_search
    · exact exists_field_values E α c hc l hl
    · eff
    · eff
  eff_use values
  · eff
  intro x hx
  rw [← hvalues] at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact ⟨v, hv, congrArg (fun y : E => (y : ℂ)) (Coeff.eval_eq v α).symm⟩

#print axioms can_field_values

end Q478.External
