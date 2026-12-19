import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Affine

open AlgebraicGeometry CategoryTheory

namespace Bridge434.Cech

universe u

theorem field_fpqc {K L : Type u} [Field K] [Field L] (i : K →+* L) :
    QuasiCompact (Spec.map (CommRingCat.ofHom i)) ∧
    Surjective (Spec.map (CommRingCat.ofHom i)) ∧
    Flat (Spec.map (CommRingCat.ofHom i)) := by
  refine ⟨inferInstance, ⟨?_⟩, inferInstance⟩
  intro x
  exact ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩

#print axioms field_fpqc

end Bridge434.Cech
