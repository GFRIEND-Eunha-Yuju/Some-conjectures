import GaloisPair
import CechChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {S A : Scheme.{0}} (f : Spec (CommRingCat.of K) ⟶ S) (a : A ⟶ S)

abbrev splitSpace (M : Type) [Field M] [Algebra K M] :=
  pullback (affineMap K M) (pullback.fst f a)

def splitSection (u : Spec (CommRingCat.of M) ⟶ A)
    (hu : u ≫ a = affineMap K M ≫ f) : Spec (CommRingCat.of M) ⟶ splitSpace f a M :=
  pullback.lift (𝟙 _) (pullback.lift (affineMap K M) u hu.symm)
    (by rw [Category.id_comp, pullback.lift_fst])

variable (u : Spec (CommRingCat.of M) ⟶ A) (hu : u ≫ a = affineMap K M ≫ f)

@[reassoc (attr := simp)] theorem splitSection_fst :
    splitSection f a u hu ≫ pullback.fst (affineMap K M) (pullback.fst f a) = 𝟙 _ :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] theorem splitSection_snd :
    splitSection f a u hu ≫ pullback.snd (affineMap K M) (pullback.fst f a) ≫
      pullback.snd f a = u := by
  rw [splitSection, pullback.lift_snd_assoc, pullback.lift_snd]

theorem split_hom_ext {W : Scheme.{0}} (i j : W ⟶ splitSpace f a M)
    (hp : i ≫ pullback.fst (affineMap K M) (pullback.fst f a) =
      j ≫ pullback.fst (affineMap K M) (pullback.fst f a))
    (hq : i ≫ pullback.snd (affineMap K M) (pullback.fst f a) ≫ pullback.snd f a =
      j ≫ pullback.snd (affineMap K M) (pullback.fst f a) ≫ pullback.snd f a) : i = j := by
  apply pullback.hom_ext
  · exact hp
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, hp,
      Category.assoc]
  · rw [Category.assoc, Category.assoc, hq]

theorem split_over {W : Scheme.{0}} (i : W ⟶ splitSpace f a M) :
    (i ≫ pullback.snd (affineMap K M) (pullback.fst f a) ≫ pullback.snd f a) ≫ a =
      (i ≫ pullback.fst (affineMap K M) (pullback.fst f a)) ≫ affineMap K M ≫ f := by
  rw [Category.assoc, Category.assoc, ← pullback.condition, Category.assoc,
    pullback.condition_assoc]

end
end Bridge434.Cech
