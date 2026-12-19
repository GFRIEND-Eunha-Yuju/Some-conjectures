import CechSplitSection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {S : Scheme.{0}} (f : Spec (CommRingCat.of K) ⟶ S)
  {I : Type} (Y : I → Scheme.{0}) (a : (∐ Y) ⟶ S)
  (L : I → IntermediateField K M) (g : ∀ i, Spec (CommRingCat.of (L i)) ⟶ Y i)
  (ho : ∀ i, g i ≫ Sigma.ι Y i ≫ a = affineMap K (L i) ≫ f)

theorem split_affine_trans (E : IntermediateField K M) :
    affineMap E M ≫ affineMap K E = affineMap K M := by
  unfold affineMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact (IsScalarTower.algebraMap_apply K E M x).symm

theorem split_affine_over (σ : M ≃ₐ[K] M) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ affineMap K M = affineMap K M :=
  galoisPair_over σ

def splitChart (w : I × (M ≃ₐ[K] M)) : Spec (CommRingCat.of M) ⟶ splitSpace f a M :=
  splitSection f a (Spec.map (CommRingCat.ofHom w.2.toRingHom) ≫
    affineMap (L w.1) M ≫ g w.1 ≫ Sigma.ι Y w.1)
    (by rw [Category.assoc, Category.assoc, Category.assoc, ho,
      ← Category.assoc (affineMap (L w.1) M), split_affine_trans, ← Category.assoc,
      split_affine_over])

@[reassoc] theorem splitChart_fst (w : I × (M ≃ₐ[K] M)) :
    splitChart f Y a L g ho w ≫ pullback.fst (affineMap K M) (pullback.fst f a) = 𝟙 _ :=
  splitSection_fst .. 

@[reassoc] theorem splitChart_snd (w : I × (M ≃ₐ[K] M)) :
    splitChart f Y a L g ho w ≫ pullback.snd (affineMap K M) (pullback.fst f a) ≫
      pullback.snd f a = Spec.map (CommRingCat.ofHom w.2.toRingHom) ≫
        affineMap (L w.1) M ≫ g w.1 ≫ Sigma.ι Y w.1 :=
  splitSection_snd ..

theorem splitChart_galois (i : I) (σ τ : M ≃ₐ[K] M) :
    splitChart f Y a L g ho (i, σ * τ) ≫ galoisPair (pullback.fst f a) σ =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ splitChart f Y a L g ho (i, τ) := by
  apply split_hom_ext f a
  · have h : galoisPair (pullback.fst f a) σ ≫
        pullback.fst (affineMap K M) (pullback.fst f a) =
        pullback.fst (affineMap K M) (pullback.fst f a) ≫
          Spec.map (CommRingCat.ofHom σ.toRingHom) := galoisPair_fst _ σ
    rw [Category.assoc, h, splitChart_fst_assoc, Category.assoc,
      splitChart_fst, Category.comp_id]
  · have h : galoisPair (pullback.fst f a) σ ≫
        pullback.snd (affineMap K M) (pullback.fst f a) =
        pullback.snd (affineMap K M) (pullback.fst f a) := galoisPair_snd _ σ
    rw [Category.assoc, ← Category.assoc (galoisPair _ σ), h, splitChart_snd,
      Category.assoc, splitChart_snd, ← Category.assoc (Spec.map (CommRingCat.ofHom σ.toRingHom)),
      ← Spec.map_comp] <;> rfl

#print axioms splitChart_galois
end
end Bridge434.Cech
