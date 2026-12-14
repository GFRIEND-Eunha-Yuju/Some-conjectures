import Q474.Arithmetic.VariableTerms
import Q474.Arithmetic.EffectiveTrial
import OAI.NumberTheory.Transcendence.Eff.Algebraic
import OAI.NumberTheory.Transcendence.Eff.Search

namespace Q474.Arithmetic
open Q474.Decision.FieldCode Polynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
noncomputable section

set_option maxHeartbeats 2500000 in
theorem effective_terms_test :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K],
      enumField K ⟶ₑ INPUT (f : ℚ[X]) (u : ℕ → ℤ) (terms : List (List K × K)),
      getE (TermsTest f u terms)) := by
  eff_intro' K f u terms
  eff_have : INPUT (a : K) (cs : List K), getE (Q474.Decision.horner a cs)
  · eff_intro a cs
    eff_apply effective_horner K a cs <;> eff
  eff_have : INPUT n : ℕ, getE (seriesValue terms n)
  · eff_intro n
    unfold seriesValue
    eff
  unfold TermsTest
  simp only [← List.mem_range]
  eff

set_option maxHeartbeats 2500000 in
theorem effective_variable_terms [EnumQbar] :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      nfData K ⟶ₑ INPUT (f : ℚ[X]) (u : ℕ → ℤ),
      ALL (_ : ∃ terms : List (List K × K), TermsTest f u terms),
      FIND terms : List (List K × K), TermsTest f u terms) := by
  let : GQOrbit := GQOrbit.assemblyStep
  eff_intro' K f u h
  eff_search
  · exact h
  · eff
  · eff_intro terms
    eff_apply can_semi_of_decide
    eff_apply effective_terms_test K f u terms <;> eff

end
end Q474.Arithmetic
