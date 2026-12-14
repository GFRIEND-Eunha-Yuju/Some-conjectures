import Q474.Arithmetic.EffectiveTrial
import Q474.Decision.AutomaticStep

/-! Compute simultaneous lists of actual quotient equations for the
torsion-cleared residue classes. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {a : K} {rel : List Rational.Code}

theorem rational_eval_surj (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) : Function.Surjective (Rational.eval a) := by
  intro x
  obtain ⟨p,hp⟩ := coverage a hgen x
  obtain ⟨q,hq⟩ := Rational.rowOK_exists hr hgen hp
  exact ⟨q, ((Rational.rowOK_iff hr hp _).mp hq).symm⟩

theorem effective_enumeration :
    Can (ALL (K : Type*) [Field K] [NumberField K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : Rational.Relation a rel), enumerate K) := by
  eff_intro' K a rel hgen hr
  eff_apply can_enum_surj (List Rational.Code) K (Rational.eval a) (rational_eval_surj hgen hr)
  · eff
  · eff_intro q
    eff_apply effective_rational_eval K a q <;> eff

theorem automatic_step_eq (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) (d : ℕ) :
    autoStep rel d = torsionStep (Module.finrank ℚ K) d := by
  rw [autoStep, hr.1, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp hgen]

theorem effective_cleared :
    Can (ALL (K : Type*) [Field K] [NumberField K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (rel : List Rational.Code) (F : List (K × Polynomial K)) (d r : ℕ),
      ALL (_ : rel.length = Module.finrank ℚ K), getE (clearedTerms F d r)) := by
  eff_intro' K rel F d r h
  rw [clearedTerms, ← h]
  eff_have : getE (torsionStep rel.length d)
  · eff_apply effective_torsionStep _ _ <;> eff
  eff_have : getE (mergeProgression F (torsionStep rel.length d) r)
  · eff_apply effective_mergeProgression K _ _ _ <;> eff
  eff_apply effective_reducedTerms K _ <;> eff

def QuotientLists (F G : List (K × Polynomial K)) (Hs : List (List (List K × K))) : Prop :=
  ∀ r < torsionStep (Module.finrank ℚ K) 1, ∃ v,
    DivisionAnswer (clearedTerms F 1 r) (clearedTerms G 1 r) v ∧
      ∀ L, v = some L → L ∈ Hs

theorem effective_quotient_lists :
    Can (ALL (K : Type*) [Field K] [NumberField K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (F G : List (K × Polynomial K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel),
      FIND Hs : List (List (List K × K)), QuotientLists F G Hs) := by
  eff_intro' K a rel F G hgen ha hr
  have he := hr.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp hgen)
  eff_have : enumerate K
  · eff_apply effective_enumeration K a rel hgen hr <;> eff
  eff_have : getE (torsionStep (Module.finrank ℚ K) 1)
  · rw [← he]
    eff_apply effective_torsionStep _ _ <;> eff
  eff_obtain vs hv := can_list_choose ℕ (Option (List (List K × K)))
    (fun r v => DivisionAnswer (clearedTerms F 1 r) (clearedTerms G 1 r) v)
    (List.range (torsionStep (Module.finrank ℚ K) 1))
  · eff
  · eff_intro r _
    eff_have : getE (clearedTerms F 1 r)
    · eff_apply effective_cleared K rel F 1 r he <;> eff
    eff_have : getE (clearedTerms G 1 r)
    · eff_apply effective_cleared K rel G 1 r he <;> eff
    eff_apply effective_division_answer K a rel _ _ hgen ha hr <;> eff
  eff_use vs.flatMap Option.toList
  · eff
  intro r h
  obtain ⟨v,hv',hh⟩ := (match_of_forall₂ hv).1 r (List.mem_range.mpr h)
  exact ⟨v,hh,fun L hL => List.mem_flatMap.mpr ⟨v,hv',by simp [hL]⟩⟩

end
end Q474.Arithmetic
