import CechBranch
import CechCancel
import CechFiniteAtlas

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency.types false
variable {K A : Type u} [Field K] [NumberField K] [CommRing A] [Algebra (𝓞 K) A]
  {B : Scheme.{u}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (q : Spec (CommRingCat.of A) ⟶ B) (S : Finset A)

theorem atlas_with_fibers [CompactSpace B] (hq : q ≫ j = affineMap (𝓞 K) A)
    (hS : Algebra.adjoin (𝓞 K) (S : Set A) = ⊤)
    [Nonempty (Place j)] (w : ∀ v : Place j, Witness j S v.1) :
    ∃ (I : Finset (Place j)) (X : I → Scheme.{u}) (a : (∐ X) ⟶ B)
      (z : (∐ X) ⟶ Spec (CommRingCat.of A)),
      Etale a ∧ Surjective a ∧ z ≫ q = a ∧
      ∀ i : I, ∃ g : Spec (CommRingCat.of (w i.val).L) ⟶ X i,
        g ≫ Sigma.ι X i ≫ z = pointMap (w i.val).point ∧
        IsPullback g (affineMap K (w i.val).L) (Sigma.ι X i ≫ a ≫ j)
          (affineMap (𝓞 K) K) := by
  obtain ⟨I, s, a, z, he, hs, hz, hi⟩ := finite_atlas_of_places j q S hq hS w
  let X : I → Scheme.{u} :=
    fun i => Spec (CommRingCat.of (away (𝓞 (w i.val).L) (w i.val).L (s i.val)))
  refine ⟨I, X, a, z, he, hs, hz, ?_⟩
  intro i
  refine ⟨pointMap (awayMap (F := (w i.val).L) (R := 𝓞 K) (s i.val)), (hi i).2, ?_⟩
  have hb := recover_base (s i.val) j q hq (w i.val).point (Sigma.ι X i ≫ z) (hi i).2
  rw [Category.assoc, Category.assoc, ← Category.assoc z q j, hz] at hb
  rw [hb]
  exact branch_square K (s i.val)

#print axioms atlas_with_fibers
end
end Bridge434.Cech
