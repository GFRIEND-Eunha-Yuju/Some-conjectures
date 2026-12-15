import CechInertiaFibers
import CechFinPlace

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open OAI.NumberTheory.Transcendence.Arith Bridge434.Inertia

namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]
  [Algebra K E] [IsGalois K E] {A ι : Type} [CommRing A] [Algebra (𝓞 K) A]
  {B : Scheme.{0}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (s : List (𝓞 K)) (q : Spec (CommRingCat.of A) ⟶ B) (S : Finset A)
  (L : ι → IntermediateField K E) (φ : ∀ i, A →ₐ[𝓞 K] L i)

theorem everywhere_with_fibers [CompactSpace B] [Nonempty B]
    (hj : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) ↔
      (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ Set.range j)
    (hq : q ≫ j = affineMap (𝓞 K) A)
    (hS : Algebra.adjoin (𝓞 K) (S : Set A) = ⊤)
    (h : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
      ∃ i, ∃ (p : Ideal (𝓞 (L i))) (_ : p.IsPrime), p.LiesOver v.asIdeal ∧
        p.ramificationIdx (𝓞 K) = 1 ∧
        ∃! ψ : A →+* (localAlgebra (F := L i) ℤ p), ∀ z, (ψ z : L i) = φ i z) :
    ∃ (I : Finset (Place j)) (f : Place j → ι)
      (X : I → Scheme.{0}) (a : (∐ X) ⟶ B) (z : (∐ X) ⟶ Spec (CommRingCat.of A)),
      Etale a ∧ Surjective a ∧ z ≫ q = a ∧
      ∀ i : I, ∃ g : Spec (CommRingCat.of (L (f i.val))) ⟶ X i,
        g ≫ Sigma.ι X i ≫ z = pointMap (φ (f i.val)) ∧
        IsPullback g (affineMap K (L (f i.val))) (Sigma.ι X i ≫ a ≫ j) (affineMap (𝓞 K) K) := by
  haveI := has_place j
  apply inertia_with_fibers j q S L φ hq hS
  intro v
  have hv := h (placeEquivFinPlace j s hj v).val (placeEquivFinPlace j s hj v).property
  rw [placeEquivFinPlace_asIdeal] at hv
  obtain ⟨i, p, hp, ho, he, ψ, hψ, _⟩ := hv
  refine ⟨i, (Inertia.exists_place_iff (L i) _ v.property
    (fun p => ∀ z ∈ S, Inertia.integralAt p (φ i z))).mp ⟨p, hp, ho, he, ?_⟩⟩
  intro z _
  rw [← hψ z]
  exact (ψ z).property

#print axioms everywhere_with_fibers
end
end Bridge434.Cech

