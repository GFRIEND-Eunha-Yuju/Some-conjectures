import Q474.Arithmetic.StackField
import Q474.Decision.RootCodes
import Q474.Decision.Normalize
import Q474.Decision.Coverage
import OAI.NumberTheory.Transcendence.Eff.MoreTools

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_polynomialCode : Eff polynomialCode :=
  eff_iff_computable.mpr polynomialCode_primrec.to_comp

theorem effective_enumField :
    Can (ALL (K : Type*) [Field K] [NumberField K] (a : K),
      letI := fieldRep a
      INPUT rel : List Rational.Code, ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : Rational.Relation a rel), enumField K) := by
  eff_intro K _ _ a
  let : ERep K := fieldRep a
  eff_intro rel hgen hr
  unfold enumField
  eff_split
  · eff_apply effective_ops K a
  eff_split
  · eff_apply effective_decEq K a rel hr
    eff
  eff_enum Rational.eval a
  · intro x
    obtain ⟨p,hp⟩ := coverage a hgen x
    obtain ⟨q,hq⟩ := Rational.rowOK_exists hr hgen hp
    exact ⟨q,((Rational.rowOK_iff hr hp q).mp hq).symm⟩
  · eff
  · eff_intro p
    eff_apply effective_read K a (polynomialCode p) _ (polynomialCode_correct a p)
    eff_apply effective_polynomialCode p
    eff

end
end Q474.Arithmetic.StackField
