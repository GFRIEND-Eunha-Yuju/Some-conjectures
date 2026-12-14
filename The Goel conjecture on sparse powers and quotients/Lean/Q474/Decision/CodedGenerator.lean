import Q474.Decision.PrimitiveCoeff
import Q474.Decision.UnityCount

/-! The only program input is the coefficient list of the defining relation.
The actual field and generator are hidden correctness parameters. -/
namespace Q474.Decision.FieldCode
open Q474.Arithmetic Q474.Arithmetic.StackField OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta
open scoped Classical
noncomputable section

structure CodedGenerator (rel : List Rational.Code) where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  a : K
  hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤
  ha : IsIntegral ℤ a
  hr : Rational.Relation a rel

attribute [instance] CodedGenerator.field CodedGenerator.nf

def generatorOfPair {input : QuotientInput} (p : CodedPair.{0} input) : CodedGenerator input.1 :=
  { K := p.K, a := p.a, hgen := p.hgen, ha := p.ha, hr := p.hr }

theorem primitiveCoeff_computable : Computable primitiveCoeff :=
  eff_iff_computable.mp effective_primitiveCoeff

theorem generator_represents {rel : List Rational.Code} (g : CodedGenerator rel) :
    Coeff.Represents (primitiveCoeff rel) g.a :=
  primitiveCoeff_represents g.hgen g.hr

theorem effective_unityCount :
    Can (ALL (K : Type) [Field K] [CharZero K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code), getE (unityCount a rel)) := by
  eff_intro' K a rel
  eff_have : getE (candidateBox a rel [])
  · eff_apply effective_candidateBox K a rel [] <;> eff
  eff_have : getE (autoStep rel 1)
  · unfold autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  unfold unityCount
  eff_apply effective_listCard K _
  · eff
  · eff

theorem effective_generator_data :
    Can (INPUT rel : List Rational.Code, ALL g : CodedGenerator rel,
      FIND u : Coeff × ℕ, Coeff.Represents u.1 g.a ∧ u.2 = NumberField.Units.torsionOrder g.K) := by
  eff_intro rel g
  let : ERep g.K := fieldRep g.a
  eff_have : fieldOps g.K
  · eff_apply effective_ops g.K g.a
  eff_have : decEqE g.K
  · eff_apply effective_decEq g.K g.a rel g.hr
    eff
  eff_have : getE g.a
  · eff_apply effective_read g.K g.a [0] _ (gen g.a)
    eff
  eff_have : getE (primitiveCoeff rel)
  · eff_apply effective_primitiveCoeff rel
    eff
  eff_have : getE (unityCount g.a rel)
  · eff_apply effective_unityCount g.K g.a rel <;> eff
  eff_use (primitiveCoeff rel,unityCount g.a rel)
  · eff
  exact ⟨generator_represents g,unityCount_eq g.hgen g.ha g.hr⟩

theorem generator_data_partrec :
    ∃ f : List Rational.Code → Part (Coeff × ℕ), Partrec f ∧
      ∀ rel (g : CodedGenerator rel), ∃ u ∈ f rel,
        Coeff.Represents u.1 g.a ∧ u.2 = NumberField.Units.torsionOrder g.K :=
  (can_param_iff_partrec CodedGenerator (fun _ g (u : Coeff × ℕ) =>
    Coeff.Represents u.1 g.a ∧ u.2 = NumberField.Units.torsionOrder g.K)).mp effective_generator_data

end
end Q474.Decision.FieldCode
