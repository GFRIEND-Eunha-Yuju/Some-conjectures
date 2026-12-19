import Mathlib
import OAI.NumberTheory.Transcendence.Geo.Point.Basic

open AlgebraicGeometry CategoryTheory

namespace Positive
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X T N : Scheme.{0}} [IsAffine T] [IsAffine N]
    {R D : Type} [CommRing R] [CommRing D]

theorem normalization_point_base (j : X ⟶ T) (i : T ⟶ Sp R) (z : X.pt D) :
    ((j ≫ T.isoSpec.hom).pt z).toRingHom.comp (Spec.preimage (T.isoSpec.inv ≫ i)).hom =
      ((j ≫ i).pt z).toRingHom := by
  change ((j ≫ T.isoSpec.hom).pt z).toRingHom.comp
    (Sp.pre (T.isoSpec.inv ≫ i)) = _
  rw [← Sp.toRingHom_pt (((j ≫ T.isoSpec.hom).pt z).toRingHom.comp
    (Sp.pre (T.isoSpec.inv ≫ i))), ← Sp.map_pt, Sp.map_pre,
    ← Scheme.pt.pt_comp, Category.assoc, Iso.hom_inv_id_assoc]

theorem normalization_point_cover (j : X ⟶ T) (q : T ⟶ N) (z : X.pt D) :
    ((j ≫ T.isoSpec.hom).pt z).toRingHom.comp
      (Spec.preimage (T.isoSpec.inv ≫ q ≫ N.isoSpec.hom)).hom =
      ((j ≫ q ≫ N.isoSpec.hom).pt z).toRingHom :=
  normalization_point_base j (q ≫ N.isoSpec.hom) z

theorem normalization_point_injective (j : X ⟶ T) [Mono j] :
    Function.Injective (fun z : X.pt D => ((j ≫ T.isoSpec.hom).pt z).toRingHom) := by
  intro z w h
  have he : (j ≫ T.isoSpec.hom).pt z = (j ≫ T.isoSpec.hom).pt w :=
    Sp.ptEquiv.injective h
  apply Scheme.pt.ext
  apply (cancel_mono (j ≫ T.isoSpec.hom)).mp
  exact congrArg Scheme.pt.hom he

#print axioms normalization_point_base
#print axioms normalization_point_cover
#print axioms normalization_point_injective
end Positive
