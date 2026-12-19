import CechWitness

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
variable {K A : Type u} [Field K] [NumberField K] [CommRing A] [Algebra (𝓞 K) A]
  {B : Scheme.{u}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (q : Spec (CommRingCat.of A) ⟶ B) (S : Finset A)

theorem integral_atlas (hq : q ≫ j = affineMap (𝓞 K) A)
    (hS : Algebra.adjoin (𝓞 K) (S : Set A) = ⊤)
    (w : ∀ v : B, Witness j S v) :
    ∃ (X : Scheme.{u}) (a : X ⟶ B) (z : X ⟶ Spec (CommRingCat.of A)),
      Etale a ∧ Surjective a ∧ z ≫ q = a ∧
      ∀ v : B, ∃ i : Spec (CommRingCat.of (w v).L) ⟶ X,
        i ≫ z = pointMap (w v).point := by
  classical
  choose s hs using fun v => chart_above j q S hq hS v (w v)
  choose ψ ht using fun v => (hs v).2
  let Y : B → Scheme.{u} := fun v => Spec (CommRingCat.of (away (𝓞 (w v).L) (w v).L (s v)))
  let p : ∀ v : B, Y v ⟶ B := fun v => ψ v ≫ q
  have he : ∀ v : B, Etale (p v) := fun v => (ht v).1
  have hall : ∀ v : B, ∃ i : B, ∃ x : Y i, p i x = v :=
    fun v => ⟨v, (ht v).2.1⟩
  obtain ⟨he', hs'⟩ := coproduct_cover (X := Y) p he hall
  obtain ⟨z, ⟨hz, hi⟩, _⟩ := coproduct_lift (X := Y) p q ψ (fun _ => rfl)
  refine ⟨∐ Y, Sigma.desc p, z, he', hs', hz, ?_⟩
  intro v
  refine ⟨pointMap (awayMap (F := (w v).L) (R := 𝓞 K) (s v)) ≫ Sigma.ι Y v, ?_⟩
  rw [Category.assoc, hi]
  exact (ht v).2.2

#print axioms integral_atlas
end
end Bridge434.Cech
