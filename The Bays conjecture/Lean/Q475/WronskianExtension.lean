import Mathlib

/- Q475 §6, optimisation check, 2026-12-13 19:05:20–19:21:22 UTC.
Compared finite primitive-element transport and differentiating a minimal
polynomial with base change of Kähler differentials. Use the latter for both
localization and arbitrary separable extension. A single lift avoids repeated
quotient-rule expansions and primitive-element computations. Test the lift on
all polynomial generators and check the resulting declaration on the VPS. -/

namespace Q475

/-- A derivation with values in the target extends across a formally étale map. -/
theorem exists_derivation_formallyEtale {K A F : Type*}
    [CommRing K] [CommRing A] [CommRing F] [Algebra K A] [Algebra K F]
    [Algebra A F] [IsScalarTower K A F] [Algebra.FormallyEtale A F]
    (d : Derivation K A F) :
    ∃ D : Derivation K F F, ∀ a, D (algebraMap A F a) = d a := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale K A F
  let f := h.lift d.liftKaehlerDifferential
  refine ⟨f.compDer (KaehlerDifferential.D K F), fun a => ?_⟩
  change f (KaehlerDifferential.D K F (algebraMap A F a)) = d a
  rw [← KaehlerDifferential.map_D K K A F]
  exact (h.lift_eq d.liftKaehlerDifferential (KaehlerDifferential.D K A a)).trans
    (d.liftKaehlerDifferential_comp_D a)

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem formallyEtale_transcendenceBasis {K F ι : Type*}
    [Field K] [Field F] [Algebra K F] [CharZero F] {t : ι → F}
    (ht : IsTranscendenceBasis K t) :
    Algebra.FormallyEtale (Algebra.adjoin K (Set.range t)) F := by
  have := ht.isAlgebraic_field
  have : Algebra.FormallyEtale (IntermediateField.adjoin K (Set.range t)) F :=
    Algebra.FormallyEtale.of_isSeparable _ F
  have : Algebra.FormallyEtale (Algebra.adjoin K (Set.range t))
      (IntermediateField.adjoin K (Set.range t)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallyEtale.comp _ (IntermediateField.adjoin K (Set.range t)) _

/-- In characteristic zero the values on a transcendence basis may be prescribed
arbitrarily, including when the remaining algebraic extension is infinite. -/
theorem exists_derivation_prescribed {K F ι : Type*}
    [Field K] [Field F] [Algebra K F] [CharZero F] {t : ι → F}
    (ht : IsTranscendenceBasis K t) (v : ι → F) :
    ∃ D : Derivation K F F, ∀ i, D (t i) = v i := by
  let : Algebra (MvPolynomial ι K) F := (MvPolynomial.aeval t).toAlgebra
  have : IsScalarTower K (MvPolynomial ι K) F :=
    IsScalarTower.of_algebraMap_eq fun k =>
      ((MvPolynomial.aeval t : MvPolynomial ι K →ₐ[K] F).commutes k).symm
  let : Algebra (MvPolynomial ι K) (Algebra.adjoin K (Set.range t)) :=
    ht.1.aevalEquiv.toAlgHom.toAlgebra
  have : IsScalarTower (MvPolynomial ι K) (Algebra.adjoin K (Set.range t)) F :=
    IsScalarTower.of_algebraMap_eq fun p => (ht.1.algebraMap_aevalEquiv p).symm
  have : Algebra.FormallyEtale (MvPolynomial ι K) (Algebra.adjoin K (Set.range t)) :=
    Algebra.FormallyEtale.of_equiv
      (AlgEquiv.ofBijective (Algebra.ofId _ _) ht.1.aevalEquiv.bijective)
  have := formallyEtale_transcendenceBasis ht
  have : Algebra.FormallyEtale (MvPolynomial ι K) F :=
    Algebra.FormallyEtale.comp _ (Algebra.adjoin K (Set.range t)) _
  obtain ⟨D, hD⟩ := exists_derivation_formallyEtale (MvPolynomial.mkDerivation K v)
  refine ⟨D, fun i => ?_⟩
  have he : algebraMap (MvPolynomial ι K) F (MvPolynomial.X i) = t i :=
    MvPolynomial.aeval_X t i
  rw [← he, hD, MvPolynomial.mkDerivation_X]

/-- The weighted Euler derivation used in the Wronskian argument. -/
theorem exists_derivation_transcendenceBasis {K F ι : Type*}
    [Field K] [Field F] [Algebra K F] [CharZero F] {t : ι → F}
    (ht : IsTranscendenceBasis K t) (c : ι → K) :
    ∃ D : Derivation K F F, ∀ i, D (t i) = algebraMap K F (c i) * t i :=
  exists_derivation_prescribed ht fun i => algebraMap K F (c i) * t i

end Q475
