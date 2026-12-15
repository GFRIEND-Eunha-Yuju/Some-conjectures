import JacPrimitive
import OAI.NumberTheory.Transcendence.Effective.StandardCode

open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta

namespace Q478.External

theorem joint_code (E : IntermediateField ℚ ℂ) [NumberField E]
    {ι : Type} [Fintype ι] (x : ι → E) :
    ∃ (α : E) (c : Coeff) (values : List Coeff), c.Represents α ∧
      ∀ j, ∃ v ∈ values, x j = v.eval α := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
  obtain ⟨c, hc⟩ := surjective_decodeCoeff (minpoly ℚ α)
  have rep : Coeff.Represents c α := ⟨hc, hα⟩
  choose v hv using fun j => rep.eval_surjective (x j)
  refine ⟨α, c, (Finset.univ.toList.map v), rep, fun j => ⟨v j, ?_, (hv j).symm⟩⟩
  exact List.mem_map.mpr ⟨j, by simp, rfl⟩

end Q478.External
