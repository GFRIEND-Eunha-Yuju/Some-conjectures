import OAI.NumberTheory.Transcendence.Eff.Basic
import OAI.NumberTheory.Transcendence.Eff.Quot
import OAI.NumberTheory.Transcendence.Eff.MvRelations
import OAI.NumberTheory.Transcendence.Eff.External
import OAI.NumberTheory.Transcendence.Effective.StandardCode

namespace OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

abbrev TestCode478 := ℕ × List (PolyCode RatCode) × PolyCode RatCode

def test478 (x : TestCode478) : Bool :=
  decide (decodePoly decodeRat x.1 x.2.2 ∈
    Ideal.span {p | p ∈ x.2.1.map (decodePoly decodeRat x.1)})

theorem test478_computable : Computable test478 := by
  apply eff_iff_computable.mp
  letI : MvIdealDec.{0,0} := MvIdealDec.assemblyStep
  unfold test478
  eff

#print axioms test478_computable
end
end OAI.NumberTheory.Transcendence.Effective

