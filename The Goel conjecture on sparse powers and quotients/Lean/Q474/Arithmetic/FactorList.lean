import Q474.Arithmetic.FactorDecision
import OAI.NumberTheory.Transcendence.Eff.Search

/-! Uniform prime factorization over a coded number field. The input
can have any finite set of variables, including none. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
variable {ι K : Type*} [Field K]

def FactorList (p : MvPolynomial ι K) (l : List (MvPolynomial ι K)) : Prop :=
  Associated l.prod p ∧ ∀ g ∈ l, Prime g

theorem exists_factorList (p : MvPolynomial ι K) (hp : p ≠ 0) : ∃ l, FactorList p l := by
  classical
  letI := field_unique_factorization K
  obtain ⟨m,hm,he⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  exact ⟨m.toList,by simpa using he,fun x hx => hm x (by simpa using hx)⟩

theorem factorList_iff {p : MvPolynomial ι K} {v : Finset (MvPolynomial ι K)}
    (hp : p ≠ 0) (hv : DivisorCover p v) (l : List (MvPolynomial ι K)) :
    FactorList p l ↔ (l.prod ∣ p ∧ p ∣ l.prod) ∧ ∀ g ∈ l,
      (¬ g ∣ 1) ∧ ∀ z ∈ v, z ∣ g → z ∣ 1 ∨ g ∣ z := by
  unfold FactorList
  rw [dvd_dvd_iff_associated]
  refine and_congr_right fun h => forall_congr' fun g => forall_congr' fun hg => ?_
  have hd : g ∣ p := (List.dvd_prod hg).trans h.dvd
  rw [← mv_irreducible_iff_prime, divisor_irreducible_iff hv hd (ne_zero_of_dvd_ne_zero hp hd)]

theorem effective_mv_prime :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (p : MvPolynomial ι K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel),
      getE (Prime p)) := by
  eff_intro' ι K +fd a rel p hgen ha hr
  eff_obtain s hs := fd eff_snd
  rw [← mv_irreducible_iff_prime]
  eff_apply effective_mv_irreducible ι K a rel s p hgen ha hr hs <;> eff

theorem effective_factorList :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (p : MvPolynomial ι K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : p ≠ 0),
      FIND l : List (MvPolynomial ι K), FactorList p l) := by
  eff_intro' ι K +fd a rel p hgen ha hr hp
  eff_obtain s hs := fd eff_snd
  eff_obtain v hv := effective_divisor_cover ι K a rel s p hgen ha hr hs hp
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : INPUT x y : MvPolynomial ι K, getE (x ∣ y)
  · eff_intro x y
    eff_apply effective_mv_dvd ι K x y <;> eff
  eff_search
  · exact exists_factorList p hp
  · eff_change enumerate (List (AddMonoidAlgebra K (ι →₀ ℕ)))
    eff
  · eff_intro l
    eff_apply can_semi_of_decide
    rw [factorList_iff hp hv]
    eff

end Q474.Arithmetic
