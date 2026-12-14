import Q474.Arithmetic.UniformDenominator
import Q474.Arithmetic.LocalizedFactors

/-! Effective prime decomposition for Laurent polynomials. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

theorem effective_shiftPolynomial :
    Can (ALL (ι R : Type) [Fintype ι] [CommRing R] [ERep ι] [ERep R],
      finData ι ⟶ₑ ringOps R ⟶ₑ getE (shiftPolynomial R ι)) := by
  eff_intro' ι R
  eff_have : getE (Finsupp.equivFunOnFinite.symm (fun _ : ι => (1 : ℕ)))
  · have he : Finsupp.equivFunOnFinite.symm (fun _ : ι => (1 : ℕ)) =
        ∑ i : ι, Finsupp.single i (1 : ℕ) := by
      ext i
      rw [Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact Finsupp.single_eq_same.symm
      · intro j _ hne
        exact Finsupp.single_eq_of_ne hne.symm
    rw [he]
    eff
  unfold shiftPolynomial
  eff

theorem effective_laurentMap :
    Can (ALL (ι R : Type) [CommRing R] [ERep ι] [ERep R],
      finData ι ⟶ₑ getE (laurentMap R ι)) := by
  eff_intro' ι R p
  eff_change getE (AddMonoidAlgebra.mapDomain (fun u : ι →₀ ℕ => fun i => (u i : ℤ))
    (p : AddMonoidAlgebra R (ι →₀ ℕ)))
  eff

theorem effective_laurent_factors :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (x : AddMonoidAlgebra K (ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : x ≠ 0),
      FIND l : List (MvPolynomial ι K),
        LocalFactorList (laurentMap K ι) (shiftPolynomial K ι) x l) := by
  eff_intro' ι K a rel x hgen ha hr hx
  eff_have : getE (shiftPolynomial K ι)
  · eff_apply effective_shiftPolynomial ι K <;> eff
  eff_have : getE (laurentMap K ι)
  · eff_apply effective_laurentMap ι K <;> eff
  eff_apply effective_localized_factors ι K _ a rel (laurentMap K ι) (shiftPolynomial K ι)
    x hgen ha hr laurentMap_injective shiftPolynomial_unit shiftPolynomial_den hx <;> eff

end
end Q474.Arithmetic

