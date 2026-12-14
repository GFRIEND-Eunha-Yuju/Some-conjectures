import Q474.Arithmetic.StackEnum
import Q474.Decision.DualCodes
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
import OAI.NumberTheory.Transcendence.Eff.External

/-! Send the actual defining relation of the stack field to the Vojta
polynomial codec. The leading coefficient is appended explicitly. -/
namespace Q474.Decision.FieldCode
open Q474.Arithmetic.StackField OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta
noncomputable section

def primitiveCoeff (rel : List Rational.Code) : Coeff :=
  (rel.map fun c => encodeRat (-Rational.decode c)) ++ [encodeRat 1]

theorem effective_primitiveCoeff : Eff primitiveCoeff := by
  unfold primitiveCoeff Rational.decode Rational.den
  eff

theorem primitiveCoeff_val (rel : List Rational.Code) :
    Coeff.val (primitiveCoeff rel) =
      Polynomial.X ^ rel.length - coordinatePoly (rel.map Rational.decode) := by
  induction rel with
  | nil =>
    change Coeff.val [encodeRat 1] = _
    simp [Coeff.val_cons,Coeff.val_nil,OAI.NumberTheory.EffectiveVojta.RatCode.val,coordinatePoly]
  | cons c rel ih =>
    change Coeff.val (encodeRat (-Rational.decode c) :: primitiveCoeff rel) = _
    rw [Coeff.val_cons,OAI.NumberTheory.EffectiveVojta.RatCode.val,decodeRat_encodeRat,ih,
      List.length_cons,List.map_cons,coordinatePoly,map_neg,pow_succ]
    ring

theorem primitiveCoeff_represents {K : Type} [Field K] [NumberField K]
    {a : K} {rel : List Rational.Code}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (hr : Rational.Relation a rel) :
    Coeff.Represents (primitiveCoeff rel) a :=
  ⟨(primitiveCoeff_val rel).trans (relation_minpoly hr),hgen⟩

theorem effective_coeff_eval :
    Can (ALL (K : Type) [Field K] [ERep K], fieldOps K ⟶ₑ
      INPUT (a : K) (q : Coeff), getE (Coeff.eval q a)) := by
  eff_intro' K a q
  unfold Coeff.eval
  eff

theorem effective_write_coeff :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel),
      INPUT x : K, FIND q : Coeff, Coeff.eval q a = x) := by
  eff_intro' K a rel hgen hr x
  eff_search
  · exact (primitiveCoeff_represents hgen hr).eval_surjective x
  · eff
  · eff_intro q
    eff_apply can_semi_of_decide
    eff_have : getE (Coeff.eval q a)
    · eff_apply effective_coeff_eval K a q <;> eff
    eff

theorem effective_write_poly :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel)
        (n : ℕ), INPUT p : MvPolynomial (Fin n) K,
        FIND l : OAI.NumberTheory.EffectiveVojta.Poly,
          OAI.NumberTheory.EffectiveVojta.Poly.val l a n = p ∧
            ∀ t ∈ l, ∀ i ∈ t.1, i < n) := by
  eff_intro' K a rel hgen hr n p
  eff_obtain l hl := can_encodePoly_good Coeff K (fun q => Coeff.eval q a)
    (fun _ => True) n p
  · simp only [and_true]
    eff_intro x
    eff_apply effective_write_coeff K a rel hgen hr x <;> eff
  · eff
  eff_use l
  · eff
  · exact ⟨hl.1,fun t ht => (hl.2 t ht).2⟩

end
end Q474.Decision.FieldCode
