import Q472.Abelian.Chart
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
Finite geometric fibres give finite coordinate algebras.  The product over
geometric points is used only to prove termination of the certificate search
in Chart.  The geometric input is finiteness over the algebraic closure,
including any auxiliary variables used for open conditions.
-/

namespace Q472.Presentation.Chart

variable {K σ : Type*} [Field K] [Finite σ]

/-- The power from the radical retains nilpotents in the original equations.
For an empty geometric fibre the product is one. -/
theorem monic_relation_of_finite_zeroLocus (I : Ideal (MvPolynomial σ K))
    (h : (MvPolynomial.zeroLocus (AlgebraicClosure K) I).Finite)
    (z : MvPolynomial σ K) :
    ∃ p : Polynomial K, p.Monic ∧ Polynomial.aeval z p ∈ I := by
  classical
  let p := ∏ x ∈ h.toFinset, minpoly K (MvPolynomial.aeval x z)
  have hp : p.Monic := by
    have integral : Algebra.IsIntegral K (AlgebraicClosure K) :=
      Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
    exact Polynomial.monic_prod_of_monic _ _ fun _ _ => minpoly.monic (integral.1 _)
  have hr : Polynomial.aeval z p ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K) I,
      MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [← Polynomial.aeval_algHom_apply]
    unfold p
    rw [map_prod]
    exact Finset.prod_eq_zero (h.mem_toFinset.mpr hx) (minpoly.aeval K _)
  change ∃ n : ℕ, (Polynomial.aeval z p) ^ n ∈ I at hr
  obtain ⟨n, hn⟩ := hr
  refine ⟨p ^ n, hp.pow n, ?_⟩
  rw [map_pow]
  exact hn

/-- A lift of each element of the quotient supplies its integral equation. -/
theorem finite_quotient_of_finite_zeroLocus (I : Ideal (MvPolynomial σ K))
    (h : (MvPolynomial.zeroLocus (AlgebraicClosure K) I).Finite) :
    Module.Finite K (MvPolynomial σ K ⧸ I) := by
  refine Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨⟨?_⟩, inferInstance⟩
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp, hz⟩ := monic_relation_of_finite_zeroLocus I h z
  refine ⟨p, hp, ?_⟩
  change Polynomial.aeval (Ideal.Quotient.mkₐ K I z) p = 0
  rw [Polynomial.aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

variable {m : ℕ} (F : Fin m → MvPolynomial σ K)
  (h : {x : σ → AlgebraicClosure K | ∀ j, MvPolynomial.aeval x (F j) = 0}.Finite)

include h in
/-- This is the finiteness argument of `ofFinite` for an affine chart. -/
theorem finite_quotient_of_finite_solutions :
    Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range F)) := by
  apply finite_quotient_of_finite_zeroLocus
  rw [MvPolynomial.zeroLocus_span]
  apply h.subset
  intro x hx j
  exact hx (F j) (Set.mem_range_self j)

include h in
/-- The existing search uses only the coefficient field and equation codes. -/
theorem succeeds_of_finite_solutions
    [Encodable (MvPolynomial σ K)] [DecidableEq (MvPolynomial σ K)]
    (codes : Codes K (MvPolynomial σ K)) (z : MvPolynomial σ K) :
    ∃ k, check codes F z k = true :=
  succeeds codes F (finite_quotient_of_finite_solutions F h) z

/-- Transport the geometric finiteness proof to the implementation ring.
The equivalence and geometric points occur only in the proof supplied to
`ofFinite`. Its certificate search is performed entirely in `S`. -/
theorem finite_quotient_of_model {S : Type*} [CommRing S] [Algebra K S]
    (e : S ≃ₐ[K] MvPolynomial σ K) (F : Fin m → S)
    (h : {x : σ → AlgebraicClosure K | ∀ j, MvPolynomial.aeval x (e (F j)) = 0}.Finite) :
    Module.Finite K (S ⧸ Ideal.span (Set.range F)) := by
  have he : Ideal.span (Set.range (e ∘ F)) =
      (Ideal.span (Set.range F)).map (e : S →+* MvPolynomial σ K) := by
    rw [Ideal.map_span]
    exact congrArg Ideal.span (Set.range_comp (⇑e) F)
  exact (Module.Finite.equiv_iff (Ideal.quotientEquivAlg _ _ e he).toLinearEquiv).mpr
    (finite_quotient_of_finite_solutions (e ∘ F) h)

end Q472.Presentation.Chart
