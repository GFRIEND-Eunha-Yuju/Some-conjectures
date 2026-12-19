import CechOpenEverywhere
import IntCoordinates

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
  {U : Scheme.{0}} (s : List (𝓞 K)) (q : U ⟶ (placeOpen K s).toScheme) (c : ∀ i, Spec (CommRingCat.of (A i)) ⟶ U)
  (L : ι → IntermediateField K E) (φ : ∀ i, A i →ₐ[𝓞 K] L i)

theorem coordinates_everywhere (hs : ∃ a ∈ s, a ≠ 0)
    (hc : ∀ i, (c i ≫ q) ≫ (placeOpen K s).ι = affineMap (𝓞 K) (A i))
    (S : ∀ i, List (A i)) (hS : ∀ i, Algebra.adjoin (𝓞 K) {x | x ∈ S i} = ⊤)
    (h : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
      ∃ i, ∃ (p : Ideal (𝓞 (L i))) (_ : p.IsPrime), p.LiesOver v.asIdeal ∧
        p.ramificationIdx (𝓞 K) = 1 ∧
        ∀ z ∈ (S i).map (φ i), integralAt p z) :
    ∃ (I : Finset (Place (placeOpen K s).ι)) (f : Place (placeOpen K s).ι → ι)
      (X : I → Scheme.{0}) (a : (∐ X) ⟶ (placeOpen K s).toScheme) (z : (∐ X) ⟶ U),
      Etale a ∧ Surjective a ∧ z ≫ q = a ∧
      ∀ i : I, ∃ g : Spec (CommRingCat.of (L (f i.val))) ⟶ X i,
        g ≫ Sigma.ι X i ≫ z = pointMap (φ (f i.val)) ≫ c (f i.val) ∧
        IsPullback g (affineMap K (L (f i.val))) (Sigma.ι X i ≫ a ≫ (placeOpen K s).ι) (affineMap (𝓞 K) K) := by
  apply open_everywhere A s q c L φ hs hc S hS
  intro v hv
  obtain ⟨i, p, hp, ho, he, hi⟩ := h v hv
  have hb (r : 𝓞 K) : integralAt p (algebraMap (𝓞 K) (L i) r) := by
    refine ⟨1, hp.one_notMem, algebraMap (𝓞 K) (𝓞 (L i)) r, ?_⟩
    rw [map_one, one_mul, ← IsScalarTower.algebraMap_apply]
  refine ⟨i, p, hp, ho, he, (Q478.External.extend_localized_base p (φ i) hb (hS i)).mp ?_⟩
  intro x hx
  exact hi _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

#print axioms coordinates_everywhere
end
end Bridge434.Cech
