import AlgebraicOracle
import HermiteEff
import OAI.NumberTheory.Transcendence.Effective.StandardCode
import OAI.NumberTheory.Transcendence.Eff.External

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

namespace Q478.External
noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1000

def fieldSpec (t : ℕ × ℕ) (c : List RatCode) : Prop :=
  ∃ z : commonField t.1 t.2, IntermediateField.adjoin ℚ {z} = ⊤ ∧
    decodeCoeff c = minpoly ℚ z

theorem field_code : ∃ f : ℕ × ℕ → List RatCode, Computable f ∧ ∀ t, fieldSpec t (f t) := by
  letI := enum_algebraic
  apply can_iff_computable.mp
  eff_intro t
  eff_have h : nfData (commonField t.1 t.2)
  · eff_apply common_eff t.1 t.2 <;> eff
  eff_obtain z hz := can_nf_primitive (commonField t.1 t.2)
  · eff
  eff_obtain c hc : FIND c, decodeCoeff c = minpoly ℚ z
  · eff_search
    · exact surjective_decodeCoeff _
    · eff
    · eff
  eff_use c
  · eff
  exact ⟨z,hz,hc⟩

#print axioms field_code
end
end Q478.External

