import FieldCodeBase

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta Q478.External IntermediateField

namespace Positive
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 300000

private theorem primitive_degree {L : Type} [Field L] [NumberField L]
    (α β : L) (hβ : ℚ⟮β⟯ = ⊤) :
    (minpoly ℚ α).natDegree = (minpoly ℚ β).natDegree ↔ ℚ⟮α⟯ = ⊤ := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) α),
    ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) β), hβ]
  exact ⟨fun h => IntermediateField.eq_of_le_of_finrank_eq le_top h, fun h => by rw [h]⟩

@[effect] theorem can_represents :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT α : M, INPUT c : Coeff, getE (c.Represents α)) := by
  letI := enum_algebraic
  eff_intro M _ hM α c
  eff_obtain β hβ := can_nf_primitive M
  · eff
  eff_via decodeCoeff c = minpoly ℚ α ∧ (minpoly ℚ α).natDegree = (minpoly ℚ β).natDegree
  · eff
  · rw [primitive_degree α β hβ]
    exact propext ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

#print axioms can_represents
end Positive
