import Q474.Arithmetic.TrialData

/-! Uniform construction of the trace box, followed by exact linear
division. The quotient result is independent of the chosen coordinates. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_termDegree :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT F : List (K × Polynomial K), getE (termDegree F)) := by
  eff_intro' K
  eff_list_induction z F ih
  · eff_change getE (0 : ℕ)
    eff
  · eff_change getE (max z.2.natDegree (termDegree F))
    eff

theorem effective_syntheticValues :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code), getE (syntheticValues a rel)) := by
  eff_intro' K a
  eff_list_induction c rel ih
  · eff_change getE ((1, []) : K × List K)
    eff
  · eff_change getE (a * (syntheticValues a rel).1 - (Rational.decode c : K),
        (syntheticValues a rel).1 :: (syntheticValues a rel).2)
    simp only [Rational.decode, Rational.den, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
    eff

theorem effective_horner :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (cs : List K), getE (Q474.Decision.horner a cs)) := by
  eff_intro' K a
  eff_list_induction c cs ih
  · rw [Q474.Decision.horner]
    eff
  · rw [Q474.Decision.horner]
    eff

theorem effective_rational_eval :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (q : List Rational.Code), getE (Rational.eval a q)) := by
  eff_intro' K a
  eff_list_induction c q ih
  · rw [Rational.eval_nil]
    eff
  · rw [Rational.eval_cons]
    simp only [Rational.decode, Rational.den, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
    eff

theorem effective_value_cover :
    Can (ALL (K : Type*) [Field K] [NumberField K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (xs : List K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel),
      FIND qs : List (List Rational.Code), CoversValues a xs qs) := by
  eff_intro' K a rel xs hgen hr
  eff_search
  · exact coversValues_exists hgen hr xs
  · eff
  · eff_intro qs
    eff_apply can_semi_of_decide
    eff_have : INPUT q : List Rational.Code, getE (Rational.eval a q)
    · eff_intro q
      eff_apply effective_rational_eval K a q <;> eff
    unfold CoversValues
    eff

theorem effective_bundleDen : Eff Rational.bundleDen :=
  eff_iff_computable.mpr Rational.bundleDen_primrec.to_comp

theorem effective_rootBound : Eff Rational.rootBound :=
  eff_iff_computable.mpr Rational.rootBound_primrec.to_comp

theorem effective_familyBound : Eff (fun p : List Rational.Code × List (List Rational.Code) =>
    familyBound p.1 p.2) := eff_iff_computable.mpr familyBound_primrec.to_comp

theorem effective_candidateBox :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (qs : List (List Rational.Code)),
      getE (candidateBox a rel qs)) := by
  eff_intro' K a rel qs
  eff_have : getE (syntheticValues a rel)
  · eff_apply effective_syntheticValues K a rel <;> eff
  eff_have : getE (Q474.Decision.horner a (syntheticValues a rel).2)
  · eff_apply effective_horner K a (syntheticValues a rel).2 <;> eff
  eff_have : getE (dualValues a rel)
  · unfold dualValues
    eff
  eff_have : getE (familyBound rel qs)
  · eff_apply effective_familyBound (rel,qs)
    eff
  eff_have : getE (Rational.bundleDen qs)
  · eff_apply effective_bundleDen qs
    eff
  eff_have : getE (Rational.rootBound rel)
  · eff_apply effective_rootBound rel
    eff
  unfold candidateBox
  eff_apply effective_trialBox K _ _ _ <;> eff

variable {K : Type*} [Field K]

def DivisionAnswer (F G : List (K × Polynomial K)) (v : Option (List (List K × K))) : Prop :=
  (v = none ∧ ∀ (H : Subgroup Kˣ), UniqueProds H →
    ∀ P Q, Models H.subtype F P → Models H.subtype G Q → ¬ Q ∣ P) ∨
  ∃ L : List (K × Polynomial K), v = some (toSeries L) ∧
    (L.map Prod.fst).Nodup ∧ (∀ z ∈ L, z.1 ≠ 0 ∧ z.2 ≠ 0) ∧
    ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList L m

theorem effective_division_answer :
    Can (ALL (K : Type*) [Field K] [NumberField K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (F G : List (K × Polynomial K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel),
      FIND v : Option (List (List K × K)), DivisionAnswer F G v) := by
  eff_intro' K a rel F G hgen ha hr
  eff_have : getE (termRatios F G)
  · unfold termRatios
    eff
  eff_obtain qs hc := effective_value_cover K a rel (termRatios F G) hgen hr
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : getE (candidateBox a rel qs)
  · eff_apply effective_candidateBox K _ _ _ <;> eff
  eff_have : getE (termDegree F)
  · eff_apply effective_termDegree K _ <;> eff
  eff_obtain v hv := effective_trial_division K F G (candidateBox a rel qs) (termDegree F)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use v
  · eff
  rcases hv with ⟨hn,s,hs⟩ | h
  · refine Or.inl ⟨hn, ?_⟩
    intro H hH P Q hf hg
    exact reject_nondivision H.subtype F G P Q hf hg hgen ha hr qs hc s hs
  exact Or.inr h

end
end Q474.Arithmetic
