import Q474.Geometry.PrimeTestSound
import Q474.Arithmetic.FactorList
import OAI.NumberTheory.Transcendence.Eff.MvRelations

namespace Q474.Geometry
open MvPolynomial Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
open scoped OAI.NumberTheory.Transcendence.Effective.Relations

noncomputable section

def primeCertificate {ι K : Type} [Field K] (I : Ideal (MvPolynomial ι K)) : Prop :=
  ∃ (n : ℕ) (J : Ideal (MvPolynomial (Option (Option (Fin n))) K))
    (q p : MvPolynomial (Option (Fin n)) K)
    (g : MvPolynomial ι K →ₐ[K] MvPolynomial (Option (Option (Fin n))) K),
    rename some q * X none - 1 ∈ J ∧ Prime p ∧
      J.comap (rename some : MvPolynomial (Option (Fin n)) K →ₐ[K] _) = Ideal.span {p} ∧
      J.comap g = I

theorem primeCertificate.sound {ι K : Type} [Field K] {I : Ideal (MvPolynomial ι K)}
    (h : primeCertificate I) : I.IsPrime := by
  obtain ⟨n, J, q, p, g, hq, hp, hc, rfl⟩ := h
  exact prime_test_sound J q p g hq hp hc

theorem effective_mv_ideal_eq :
    Can (ALL (ι K : Type) [Field K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ INPUT I J : Ideal (MvPolynomial ι K), getE (I = J)) := by
  eff_intro' ι K I J
  rw [le_antisymm_iff]
  eff [Relations.mem_mvPoly]

theorem semi_primeCertificate :
    Can (ALL (ι K : Type) [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (I : Ideal (MvPolynomial ι K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel),
      semi (primeCertificate I)) := by
  eff_intro' ι K a rel I hgen ha hr
  unfold primeCertificate
  eff_apply can_semi_exists
  · eff
  eff_intro n
  eff_have : enumerate (MvPolynomial (Option (Option (Fin n))) K)
  · eff_change enumerate (AddMonoidAlgebra K (Option (Option (Fin n)) →₀ ℕ))
    eff
  eff_have : enumerate (MvPolynomial (Option (Fin n)) K)
  · eff_change enumerate (AddMonoidAlgebra K (Option (Fin n) →₀ ℕ))
    eff
  eff_apply can_semi_exists
  · eff
  eff_intro J
  eff_apply can_semi_exists
  · eff
  eff_intro q
  eff_apply can_semi_exists
  · eff
  eff_intro p
  eff_apply can_semi_exists
  · eff
  eff_intro g
  eff_have : getE (Prime p)
  · eff_apply Q474.Arithmetic.effective_mv_prime (Option (Fin n)) K a rel p hgen ha hr <;> eff
  eff_apply can_semi_of_decide
  eff [effective_mv_ideal_eq, Relations.mem_mvPoly]

end
end Q474.Geometry
