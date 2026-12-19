import CechFibers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 1800
variable {K E A ι : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E] [CommRing A] [Algebra (𝓞 K) A]
  {B : Scheme.{0}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (q : Spec (CommRingCat.of A) ⟶ B) (S : Finset A)
  (L : ι → IntermediateField K E) (φ : ∀ i, A →ₐ[𝓞 K] L i)

theorem inertia_with_fibers [CompactSpace B] [Nonempty (Place j)]
    (hq : q ≫ j = affineMap (𝓞 K) A)
    (hS : Algebra.adjoin (𝓞 K) (S : Set A) = ⊤)
    (h : ∀ v : Place j, ∃ i, ∃ w : Ideal (𝓞 E),
      w.IsPrime ∧ w.LiesOver (basePrime j v.1).asIdeal ∧
      w.inertia Gal(E/K) ≤ (L i).fixingSubgroup ∧
      ∀ z ∈ S, Inertia.integralAt (w.under (𝓞 (L i))) (φ i z)) :
    ∃ (I : Finset (Place j)) (f : Place j → ι)
      (X : I → Scheme.{0}) (a : (∐ X) ⟶ B) (z : (∐ X) ⟶ Spec (CommRingCat.of A)),
      Etale a ∧ Surjective a ∧ z ≫ q = a ∧
      ∀ i : I, ∃ g : Spec (CommRingCat.of (L (f i.val))) ⟶ X i,
        g ≫ Sigma.ι X i ≫ z = pointMap (φ (f i.val)) ∧
        IsPullback g (affineMap K (L (f i.val))) (Sigma.ι X i ≫ a ≫ j) (affineMap (𝓞 K) K) := by
  classical
  choose f hf using h
  have hv (v : Place j) : ∃ p : Ideal (𝓞 (L (f v))), p.IsPrime ∧
      p.LiesOver (basePrime j v.1).asIdeal ∧ p.ramificationIdx (𝓞 K) = 1 ∧
      ∀ z ∈ S, Inertia.integralAt p (φ (f v) z) :=
    (Inertia.exists_place_iff (L (f v)) (basePrime j v.1).asIdeal v.2
      (fun p => ∀ z ∈ S, Inertia.integralAt p (φ (f v) z))).mpr (hf v)
  choose p hp using hv
  let w : ∀ v : Place j, Witness j S v.1 := fun v =>
    witness_of_prime j S v.1 (φ (f v)) (p v)
      (hp := (hp v).1) (hp v).2.1 (hp v).2.2.1 (hp v).2.2.2
  obtain ⟨I, X, a, z, he, hs, hz, hi⟩ := atlas_with_fibers j q S hq hS w
  exact ⟨I, f, X, a, z, he, hs, hz, hi⟩

#print axioms inertia_with_fibers
end
end Bridge434.Cech
