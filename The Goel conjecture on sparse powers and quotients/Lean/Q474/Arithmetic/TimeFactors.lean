import Q474.Arithmetic.LaurentFactors

/-! Inverting the exponential variables and keeping the time
variable polynomial preserves exactly the required factorization. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

variable {ι K : Type} [Field K]

def timeLaurentMap (K ι : Type) [Field K] :
    MvPolynomial (Option ι) K →+* AddMonoidAlgebra (Polynomial K) (ι → ℤ) :=
  (laurentMap (Polynomial K) ι).comp (MvPolynomial.optionEquivRight K ι).toRingHom

theorem timeLaurentMap_injective : Function.Injective (timeLaurentMap K ι) :=
  laurentMap_injective.comp (MvPolynomial.optionEquivRight K ι).injective

variable [Fintype ι]

def shiftTime (K ι : Type) [Field K] [Fintype ι] : MvPolynomial (Option ι) K :=
  (MvPolynomial.optionEquivRight K ι).symm (shiftPolynomial (Polynomial K) ι)

theorem timeLaurentMap_shift :
    timeLaurentMap K ι (shiftTime K ι) =
      laurentMap (Polynomial K) ι (shiftPolynomial (Polynomial K) ι) := by
  exact congrArg (laurentMap (Polynomial K) ι)
    ((MvPolynomial.optionEquivRight K ι).apply_symm_apply _)

theorem shiftTime_unit : IsUnit (timeLaurentMap K ι (shiftTime K ι)) := by
  rw [timeLaurentMap_shift]
  exact shiftPolynomial_unit

theorem shiftTime_den (x : AddMonoidAlgebra (Polynomial K) (ι → ℤ)) :
    ∃ (d : ℕ) (p : MvPolynomial (Option ι) K),
      x * timeLaurentMap K ι (shiftTime K ι) ^ d = timeLaurentMap K ι p := by
  obtain ⟨d,p,hp⟩ := shiftPolynomial_den x
  refine ⟨d,(MvPolynomial.optionEquivRight K ι).symm p,?_⟩
  rw [timeLaurentMap_shift,hp]
  exact congrArg (laurentMap (Polynomial K) ι)
    ((MvPolynomial.optionEquivRight K ι).apply_symm_apply p).symm

theorem effective_timeLaurentMap :
    Can (ALL (ι K : Type) [Field K] [ERep ι] [ERep K],
      finData ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ getE (timeLaurentMap K ι)) := by
  eff_intro' ι K p
  eff_change getE (laurentMap (Polynomial K) ι (MvPolynomial.optionEquivRight K ι p))
  eff_apply effective_laurentMap ι (Polynomial K) _ <;> eff

theorem effective_time_factors :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code)
        (x : AddMonoidAlgebra (Polynomial K) (ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : x ≠ 0),
      FIND l : List (MvPolynomial (Option ι) K),
        LocalFactorList (timeLaurentMap K ι) (shiftTime K ι) x l) := by
  eff_intro' ι K a rel x hgen ha hr hx
  eff_have : getE (shiftPolynomial (Polynomial K) ι)
  · eff_apply effective_shiftPolynomial ι (Polynomial K) <;> eff
  eff_have : getE (shiftTime K ι)
  · unfold shiftTime
    eff
  eff_have : getE (timeLaurentMap K ι)
  · eff_apply effective_timeLaurentMap ι K <;> eff
  eff_apply effective_localized_factors (Option ι) K _ a rel (timeLaurentMap K ι) (shiftTime K ι)
    x hgen ha hr timeLaurentMap_injective shiftTime_unit shiftTime_den hx <;> eff

end
end Q474.Arithmetic

