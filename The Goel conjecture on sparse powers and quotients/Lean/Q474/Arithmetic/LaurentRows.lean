import Q474.Arithmetic.EffectiveRows
import Q474.Arithmetic.TimeFactors

namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

set_option maxHeartbeats 2400000 in
theorem effective_laurent_rows :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (x y : AddMonoidAlgebra K (ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : x ≠ 0) (_ : y ≠ 0),
      FIND z : RowData (MvPolynomial ι K) (AddMonoidAlgebra K (ι → ℤ)),
        JointRows (laurentMap K ι) x y z) := by
  eff_intro' ι K a rel x y hgen ha hr hx hy
  letI := field_unique_factorization K
  letI := addLaurent_ufd K ι
  eff_obtain l hl := effective_laurent_factors ι K a rel (x * y) hgen ha hr (mul_ne_zero hx hy)
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : getE (laurentMap K ι)
  · eff_apply effective_laurentMap ι K <;> eff
  eff_apply effective_jointRows ι K _ (laurentMap K ι) x y l (shiftPolynomial K ι)
    laurentMap_injective shiftPolynomial_den hx hy hl <;> eff

set_option maxHeartbeats 2400000 in
theorem effective_time_rows :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code)
        (x y : AddMonoidAlgebra (Polynomial K) (ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : x ≠ 0) (_ : y ≠ 0),
      FIND z : RowData (MvPolynomial (Option ι) K) (AddMonoidAlgebra (Polynomial K) (ι → ℤ)),
        JointRows (timeLaurentMap K ι) x y z) := by
  eff_intro' ι K a rel x y hgen ha hr hx hy
  letI := field_unique_factorization K
  letI := addLaurent_ufd (Polynomial K) ι
  eff_obtain l hl := effective_time_factors ι K a rel (x * y) hgen ha hr (mul_ne_zero hx hy)
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : getE (timeLaurentMap K ι)
  · eff_apply effective_timeLaurentMap ι K <;> eff
  eff_apply effective_jointRows (Option ι) K _ (timeLaurentMap K ι) x y l (shiftTime K ι)
    timeLaurentMap_injective shiftTime_den hx hy hl <;> eff

end
end Q474.Arithmetic
