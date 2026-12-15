import CechFamilyBranch
import CechFinPlace

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open OAI.NumberTheory.Transcendence.Arith Bridge434.Inertia
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]
  [Algebra K E] [IsGalois K E] {ι : Type} (A : ι → Type)
  [∀ i, CommRing (A i)] [∀ i, Algebra (𝓞 K) (A i)]
  {B U : Scheme.{0}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (s : List (𝓞 K)) (q : U ⟶ B) (c : ∀ i, Spec (CommRingCat.of (A i)) ⟶ U)
  (L : ι → IntermediateField K E) (φ : ∀ i, A i →ₐ[𝓞 K] L i)

theorem family_everywhere [CompactSpace B] [Nonempty B]
    (hj : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) ↔
      (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ Set.range j)
    (hc : ∀ i, (c i ≫ q) ≫ j = affineMap (𝓞 K) (A i))
    (S : ∀ i, List (A i)) (hS : ∀ i, Algebra.adjoin (𝓞 K) {x | x ∈ S i} = ⊤)
    (h : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
      ∃ i, ∃ (p : Ideal (𝓞 (L i))) (_ : p.IsPrime), p.LiesOver v.asIdeal ∧
        p.ramificationIdx (𝓞 K) = 1 ∧
        ∃! ψ : A i →+* (localAlgebra (F := L i) ℤ p), ∀ z, (ψ z : L i) = φ i z) :
    ∃ (I : Finset (Place j)) (f : Place j → ι)
      (X : I → Scheme.{0}) (a : (∐ X) ⟶ B) (z : (∐ X) ⟶ U),
      Etale a ∧ Surjective a ∧ z ≫ q = a ∧
      ∀ i : I, ∃ g : Spec (CommRingCat.of (L (f i.val))) ⟶ X i,
        g ≫ Sigma.ι X i ≫ z = pointMap (φ (f i.val)) ≫ c (f i.val) ∧
        IsPullback g (affineMap K (L (f i.val))) (Sigma.ι X i ≫ a ≫ j) (affineMap (𝓞 K) K) := by
  classical
  have branches (v : Place j) :
      ∃ (i : ι) (Y : Scheme.{0}) (ψ : Y ⟶ U), Etale (ψ ≫ q) ∧ (∃ x, (ψ ≫ q) x = v.val) ∧
        ∃ g : Spec (CommRingCat.of (L i)) ⟶ Y, g ≫ ψ = pointMap (φ i) ≫ c i ∧
          IsPullback g (affineMap K (L i)) (ψ ≫ q ≫ j) (affineMap (𝓞 K) K) := by
    have hv := h (placeEquivFinPlace j s hj v).val (placeEquivFinPlace j s hj v).property
    rw [placeEquivFinPlace_asIdeal] at hv
    obtain ⟨i, p, hp, ho, he, ψ, hψ, _⟩ := hv
    refine ⟨i, family_branch j q (c i) (φ i) v (hc i) (S i).toFinset ?_ p ho he ?_⟩
    · have hs : ((S i).toFinset : Set (A i)) = {x | x ∈ S i} := by ext x; simp
      rw [hs, hS i]
    · intro x
      rw [← hψ x]
      exact (ψ x).property
  choose f Y ψ hψ using branches
  obtain ⟨I, a, z, he, hs, hz, hi⟩ := family_cover j q Y ψ
    (fun v => (hψ v).1) (fun v => (hψ v).2.1)
  refine ⟨I, f, fun i => Y i.val, a, z, he, hs, hz, ?_⟩
  intro i
  obtain ⟨g, hg, hpb⟩ := (hψ i.val).2.2
  refine ⟨g, by rw [hi]; exact hg, ?_⟩
  rw [← hz, Category.assoc, ← Category.assoc (Sigma.ι _ i) z, hi]
  exact hpb

#print axioms family_everywhere
end
end Bridge434.Cech


