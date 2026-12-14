import Mathlib
import Q476.GeomResidueRank

/-!
# Q476. Degree of the restriction to a prime

For prime ideals p and q, Mathlib supplies the fraction-field structures
of p.ResidueField over A / p and q.ResidueField over B / q. The square of
localizations and generic fields commutes because it commutes on A.
Only the local ring of the base at p has to be a valuation ring.
-/

namespace Q476.GeomRestrictionRank

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]

/-- The embedding of the generic fields induced by an embedding of domains. -/
noncomputable abbrev fractionMap (φ : A →+* B) (hinj : Function.Injective φ) :
    FractionRing A →+* FractionRing B :=
  IsFractionRing.map hinj

theorem fractionMap_apply (φ : A →+* B) (hinj : Function.Injective φ) (x : A) :
    fractionMap φ hinj (algebraMap A (FractionRing A) x) =
      algebraMap B (FractionRing B) (φ x) := by
  unfold fractionMap IsFractionRing.map
  rw [IsLocalization.map_eq]

variable (p : Ideal A) (q : Ideal B) [p.IsPrime] [q.IsPrime]

/-- On representatives the residue-field embedding acts by the given ring map. -/
theorem residueMap_mk (φ : A →+* B) (hpq : p = q.comap φ) (x : A) :
    Ideal.ResidueField.map p q φ hpq
        (algebraMap (A ⧸ p) p.ResidueField (Ideal.Quotient.mk p x)) =
      algebraMap (B ⧸ q) q.ResidueField (Ideal.Quotient.mk q (φ x)) := by
  rw [Ideal.algebraMap_quotient_residueField_mk,
    Ideal.algebraMap_quotient_residueField_mk,
    Ideal.ResidueField.map_algebraMap]

/-- The map on local rings is the restriction of the generic embedding. -/
theorem localization_square (φ : A →+* B) (hinj : Function.Injective φ)
    (hpq : p = q.comap φ) :
    (fractionMap φ hinj).comp (algebraMap (Localization.AtPrime p) (FractionRing A)) =
      (algebraMap (Localization.AtPrime q) (FractionRing B)).comp
        (Localization.localRingHom p q φ hpq) := by
  apply IsLocalization.ringHom_ext p.primeCompl
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, Localization.localRingHom_to_map,
    ← IsScalarTower.algebraMap_apply, fractionMap_apply]

/-- Keep the scalar action explicit when identifying the algebra induced by
the local ring map with the one attached to the residue-field embedding. -/
private def degreeBound (k l : Type*) [Field k] [Field l] (a : Algebra k l) (r : ℕ) : Prop :=
  letI := a
  FiniteDimensional k l ∧ Module.finrank k l ≤ r

/-- The degree over the prime is finite and bounded by the generic degree.
For a DVR at p the valuation-ring hypothesis is supplied by typeclass inference. -/
theorem finite_and_finrank_le [ValuationRing (Localization.AtPrime p)]
    (φ : A →+* B) (hinj : Function.Injective φ) (hpq : p = q.comap φ) :
    letI := (fractionMap φ hinj).toAlgebra
    letI := (Ideal.ResidueField.map p q φ hpq).toAlgebra
    FiniteDimensional (FractionRing A) (FractionRing B) →
      FiniteDimensional p.ResidueField q.ResidueField ∧
        Module.finrank p.ResidueField q.ResidueField ≤
          Module.finrank (FractionRing A) (FractionRing B) := by
  letI := (fractionMap φ hinj).toAlgebra
  change FiniteDimensional (FractionRing A) (FractionRing B) →
    degreeBound p.ResidueField q.ResidueField (Ideal.ResidueField.map p q φ hpq).toAlgebra
      (Module.finrank (FractionRing A) (FractionRing B))
  intro hfin
  haveI : FiniteDimensional (FractionRing A) (FractionRing B) := hfin
  letI := (Localization.localRingHom p q φ hpq).toAlgebra
  letI : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom p q φ hpq
  letI := ((fractionMap φ hinj).comp
    (algebraMap (Localization.AtPrime p) (FractionRing A))).toAlgebra
  haveI : IsScalarTower (Localization.AtPrime p) (FractionRing A) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq' (localization_square p q φ hinj hpq)
  have heq : (inferInstance : Algebra p.ResidueField q.ResidueField) =
      (Ideal.ResidueField.map p q φ hpq).toAlgebra := by
    apply Algebra.algebra_ext
    intro z
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := Localization.AtPrime p) z
    rfl
  rw [← heq]
  exact GeomResidueRank.finite_and_finrank_le
    (Localization.AtPrime p) (Localization.AtPrime q) (FractionRing A) (FractionRing B)

end Q476.GeomRestrictionRank
