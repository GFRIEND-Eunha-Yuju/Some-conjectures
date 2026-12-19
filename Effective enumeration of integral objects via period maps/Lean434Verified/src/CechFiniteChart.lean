import CechChart

open AlgebraicGeometry CategoryTheory NumberField

namespace Bridge434.Cech

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1400
set_option backward.isDefEq.respectTransparency.types false

theorem finite_chart {K : Type} [Field K] [NumberField K] {A : Type}
    [CommRing A] [Algebra (𝓞 K) A]
    (f : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (𝓞 K)))
    [LocallyOfFiniteType f] (he : f = affineMap (𝓞 K) A) :
    ∃ S : List A, Algebra.adjoin (𝓞 K) {x | x ∈ S} = ⊤ := by
  classical
  have ht : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) A))) := by
    change LocallyOfFiniteType (affineMap (𝓞 K) A)
    rw [← he]
    infer_instance
  have hf : RingHom.FiniteType (algebraMap (𝓞 K) A) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht
  obtain ⟨s, hs⟩ := (RingHom.finiteType_algebraMap.mp hf).out
  refine ⟨s.toList, ?_⟩
  have h : {x | x ∈ s.toList} = (s : Set A) := by
    ext x
    simp
  rw [h]
  exact hs

#print axioms finite_chart
end Bridge434.Cech
