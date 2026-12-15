import Mathlib

open AlgebraicGeometry CategoryTheory CommRingCat

namespace Bridge434.Cech
universe u

variable {R D K L : Type u} [CommRing R] [CommRing D] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra D L]

theorem localization_spec_square (f : R →+* D) (g : K →+* L)
    (h : g.comp (algebraMap R K) = (algebraMap D L).comp f)
    (M : Submonoid R) [IsLocalization M K] [IsLocalization (M.map f) L] :
    IsPullback (Spec.map (ofHom (algebraMap D L))) (Spec.map (ofHom g))
      (Spec.map (ofHom f)) (Spec.map (ofHom (algebraMap R K))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization f g h M)

theorem fraction_square (R D K L : Type u) [CommRing R] [CommRing D]
    [CommRing K] [CommRing L] [Algebra R K] [Algebra D L] [Algebra R D]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R D L]
    (M : Submonoid R) [IsLocalization M K] [IsLocalization (M.map (algebraMap R D)) L] :
    IsPullback (Spec.map (ofHom (algebraMap D L))) (Spec.map (ofHom (algebraMap K L)))
      (Spec.map (ofHom (algebraMap R D))) (Spec.map (ofHom (algebraMap R K))) :=
  localization_spec_square (algebraMap R D) (algebraMap K L)
    ((IsScalarTower.algebraMap_eq R K L).symm.trans (IsScalarTower.algebraMap_eq R D L)) M

#print axioms fraction_square
end Bridge434.Cech
