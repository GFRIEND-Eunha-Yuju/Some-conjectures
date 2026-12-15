import OAI.NumberTheory.EffectiveVojta.SolverTheorems
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

theorem patch_root {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F]
    {c : Coeff} {α : K} (hc : c.Represents α) {β : F} (hβ : c.eval β = 0) :
    ∃ f : K →+* F, f α = β :=
  Coeff.Represents.lift hc β hβ

#print axioms patch_root

end Q478.External
