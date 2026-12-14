import Q474.Arithmetic.RawDivision
import Q474.Arithmetic.StackSeries

/-! Uniform computation from a field relation and two stack-encoded
recurrences. The field and its generator are hidden correctness parameters. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section
universe u

structure CodedPair (input : QuotientInput) where
  K : Type u
  [field : Field K]
  [nf : NumberField K]
  a : K
  F : List (List K × K)
  G : List (List K × K)
  hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤
  ha : IsIntegral ℤ a
  hr : Rational.Relation a input.1
  hf : SeriesRepresents a input.2.2.1 F
  hg : SeriesRepresents a input.2.2.2 G

attribute [instance] CodedPair.field CodedPair.nf

abbrev QuotientFamilyCode := List (List (List Code × Code))

def EncodedQuotients (u : QuotientInput) (p : CodedPair u) (l : QuotientFamilyCode) : Prop :=
  ∃ Hs, List.Forall₂ (SeriesRepresents p.a) l Hs ∧
    QuotientLists (decodedTerms p.F) (decodedTerms p.G) Hs

theorem effective_encoded_quotients :
    Can (INPUT input : QuotientInput, ALL p : CodedPair.{u} input,
      FIND l : QuotientFamilyCode, EncodedQuotients input p l) := by
  eff_intro input p
  let : ERep p.K := fieldRep p.a
  eff_have : fieldOps p.K
  · eff_apply effective_ops p.K p.a
  eff_have : decEqE p.K
  · eff_apply effective_decEq p.K p.a input.1 p.hr
    eff
  eff_have : getE p.a
  · eff_apply effective_read p.K p.a [0] _ (gen p.a)
    eff
  eff_have : getE p.F
  · eff_apply effective_read_series p.K p.a input.2.2.1 _ p.hf
    eff
  eff_have : getE p.G
  · eff_apply effective_read_series p.K p.a input.2.2.2 _ p.hg
    eff
  eff_have : getE (decodedTerms p.F)
  · eff_apply effective_decodedTerms p.K p.F <;> eff
  eff_have : getE (decodedTerms p.G)
  · eff_apply effective_decodedTerms p.K p.G <;> eff
  eff_obtain Hs hh := effective_quotient_lists p.K p.a input.1 (decodedTerms p.F)
    (decodedTerms p.G) p.hgen p.ha p.hr
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain l hl := effective_write_family p.K p.a Hs
  · eff
  eff_use l
  · eff
  · exact ⟨Hs,hl,hh⟩

theorem quotient_lists_partrec :
    ∃ f : QuotientInput → Part QuotientFamilyCode, Partrec f ∧
      ∀ input (p : CodedPair.{u} input), ∃ l ∈ f input, EncodedQuotients input p l :=
  (can_param_iff_partrec CodedPair EncodedQuotients).mp effective_encoded_quotients

end
end Q474.Arithmetic.StackField
