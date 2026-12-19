import HermiteUniform
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local OAI.NumberTheory.EffectiveVojta
namespace Q478.External
theorem coded_discr {K : IntermediateField ℚ ℂ} [NumberField K]
    (α : K) (c : Coeff) (hc : c.Represents α) :
    (NumberField.discr K).natAbs ≤ Arith.inputDiscrBound c :=
  Arith.discr_le_inputDiscrBound α c hc.1 hc.2
end Q478.External
