import Q474.Geometry.PrimeNegative
import Q474.Geometry.PrimeTest

namespace Q474.Geometry
open Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective

noncomputable section

theorem effective_mv_ideal_prime :
    Can (ALL (ι K : Type) [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (I : Ideal (MvPolynomial ι K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel),
      getE I.IsPrime) := by
  eff_intro' ι K +fd a rel I hgen ha hr
  eff_obtain l hl := fd eff_snd
  classical
  letI : Fintype ι := Fintype.ofList l hl
  eff_apply can_decide_semi
  · rw [show I.IsPrime ↔ primeCertificate I from
      ⟨prime_test_complete I, primeCertificate.sound⟩]
    eff_apply semi_primeCertificate ι K a rel I hgen ha hr <;> eff
  · eff_apply semi_not_mv_ideal_prime ι K I <;> eff

end
end Q474.Geometry

