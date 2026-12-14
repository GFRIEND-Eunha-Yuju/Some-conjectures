import Mathlib

open CategoryTheory AlgebraicGeometry

namespace Q473.Division

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in
private theorem etale_of_reduced_finite_algebra (K A : Type) [Field K] [CharZero K]
    [CommRing A] [Algebra K A] [Module.Finite K A] [_root_.IsReduced A] :
    Algebra.Etale K A := by
  have : IsArtinianRing A := .of_finite K A
  apply (Algebra.Etale.iff_exists_algEquiv_prod K A).mpr
  refine ⟨MaximalSpectrum A, inferInstance, fun m => A ⧸ m.asIdeal, inferInstance,
    inferInstance, (IsArtinianRing.equivPi A).restrictScalars K, ?_⟩
  intro m
  exact ⟨inferInstance, inferInstance⟩

/-- A finite reduced scheme in characteristic zero is étale over its ground field. -/
theorem etale_of_finite_reduced {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [IsFinite f] [AlgebraicGeometry.IsReduced X] : Etale f := by
  have : IsAffine X := isAffine_of_isAffineHom f
  suffices Etale (X.isoSpec.inv ≫ f) by
    simpa only [Iso.hom_inv_id_assoc] using
      (inferInstance : Etale (X.isoSpec.hom ≫ X.isoSpec.inv ≫ f))
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
  rw [← hφ, HasRingHomProperty.Spec_iff (P := @Etale)]
  let : Algebra K Γ(X, ⊤) := φ.hom.toAlgebra
  have : Module.Finite K Γ(X, ⊤) :=
    (IsFinite.SpecMap_iff φ).mp (by rw [hφ]; infer_instance)
  change RingHom.Etale (algebraMap K Γ(X, ⊤))
  rw [RingHom.etale_algebraMap]
  exact etale_of_reduced_finite_algebra K _

/-- Finite Jacobson spaces are discrete. In particular, properness gives a finite
morphism here without an additional separation assumption on the points. -/
theorem finite_etale_of_finite_points {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [IsProper f] [AlgebraicGeometry.IsReduced X] [Finite X] :
    IsFinite f ∧ Etale f := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : DiscreteTopology X := inferInstance
  have : IsAffine X := inferInstance
  have : IsFinite f := (IsFinite.iff_isProper_and_isAffineHom (f := f)).mpr
    ⟨inferInstance, inferInstance⟩
  exact ⟨this, etale_of_finite_reduced f⟩

end Q473.Division
