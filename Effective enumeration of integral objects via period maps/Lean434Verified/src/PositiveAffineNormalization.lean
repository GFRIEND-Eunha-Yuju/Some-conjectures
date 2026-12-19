import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Positive
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

variable {T N : Scheme.{0}} [IsAffine T] [IsAffine N] {R : Type} [CommRing R]

theorem normalization_base_finite (i : T ⟶ Spec (CommRingCat.of R)) [IsFinite i] :
    (Spec.preimage (T.isoSpec.inv ≫ i)).hom.Finite := by
  apply (IsFinite.SpecMap_iff _).mp
  rw [Spec.map_preimage]
  infer_instance

theorem normalization_cover_finite (q : T ⟶ N) [IsFinite q] :
    (Spec.preimage (T.isoSpec.inv ≫ q ≫ N.isoSpec.hom)).hom.Finite := by
  apply (IsFinite.SpecMap_iff _).mp
  rw [Spec.map_preimage]
  infer_instance

theorem normalization_cover_etale (q : T ⟶ N) [Etale q] :
    (Spec.preimage (T.isoSpec.inv ≫ q ≫ N.isoSpec.hom)).hom.Etale := by
  have h : Etale (Spec.map (Spec.preimage (T.isoSpec.inv ≫ q ≫ N.isoSpec.hom))) := by
    rw [Spec.map_preimage]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp h

theorem normalization_cover_unramified (q : T ⟶ N) [Etale q] :
    (Spec.preimage (T.isoSpec.inv ≫ q ≫ N.isoSpec.hom)).hom.FormallyUnramified :=
  (normalization_cover_etale q).formallyUnramified

theorem affine_normalization_algebras (i : T ⟶ Spec (CommRingCat.of R)) [IsFinite i]
    (q : T ⟶ N) [IsFinite q] [Etale q] :
    letI : Algebra R Γ(T, ⊤) := (Spec.preimage (T.isoSpec.inv ≫ i)).hom.toAlgebra
    letI : Algebra Γ(N, ⊤) Γ(T, ⊤) :=
      (Spec.preimage (T.isoSpec.inv ≫ q ≫ N.isoSpec.hom)).hom.toAlgebra
    Module.Finite R Γ(T, ⊤) ∧ Module.Finite Γ(N, ⊤) Γ(T, ⊤) ∧
      Algebra.FormallyUnramified Γ(N, ⊤) Γ(T, ⊤) :=
  ⟨normalization_base_finite i, normalization_cover_finite q,
    normalization_cover_unramified q⟩

#print axioms affine_normalization_algebras
end Positive
