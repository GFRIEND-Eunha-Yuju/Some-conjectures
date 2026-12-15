import SplitRatio
import GaloisPair
open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 1800
variable {S A W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {f : Spec (CommRingCat.of K) ⟶ S} {a : A ⟶ S}

theorem splitMap_galois {q : W ⟶ S} (i : W ⟶ A) (hi : i ≫ a = q)
    (σ : M ≃ₐ[K] M) :
    galoisPair (pullback.fst f q) σ ≫ splitMap (Spec.map (CommRingCat.ofHom (algebraMap K M))) f i hi =
      splitMap (Spec.map (CommRingCat.ofHom (algebraMap K M))) f i hi ≫ galoisPair (pullback.fst f a) σ := by
  apply pullback.hom_ext <;> simp
variable (z : pullback (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ⟶ D.R)
  (x : Spec (CommRingCat.of M) ⟶ D.U)
  (ht : z ≫ D.t = pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ≫ x)
  (u : (M ≃ₐ[K] M) → (Spec (CommRingCat.of M) ⟶ D.R))
  (eqv : ∀ σ, ∃ e, D.join (galoisPair (pullback.fst f a) σ ≫ z)
    (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ≫ u σ) e = z)

include eqv in
theorem split_component_fixed {q : W ⟶ S} (i : W ⟶ A) (hi : i ≫ a = q)
    (σ : M ≃ₐ[K] M) :
    ∃ e, D.join (galoisPair (pullback.fst f q) σ ≫ splitMap (Spec.map (CommRingCat.ofHom (algebraMap K M))) f i hi ≫ z)
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f q) ≫ u σ) e = splitMap (Spec.map (CommRingCat.ofHom (algebraMap K M))) f i hi ≫ z := by
  obtain ⟨e,h⟩ := eqv σ
  have he := congrArg (fun r => splitMap (Spec.map (CommRingCat.ofHom (algebraMap K M))) f i hi ≫ r) h
  try dsimp only at he
  rw [D.pre_join] at he
  simp only [splitMap_fst_assoc,← Category.assoc,← splitMap_galois] at he
  simp only [Category.assoc,splitMap_fst_assoc] at he
  exact ⟨_,he⟩

include eqv in
theorem splitRatio_fixed (σ : M ≃ₐ[K] M) :
    galoisPair (pullback.fst f (base a)) σ ≫ splitRatio (D := D) z x ht =
      splitRatio (D := D) z x ht := by
  unfold splitRatio
  apply div_fixed (D := D) _ _ _ _ (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f (base a)) ≫ u σ)
  · exact split_component_fixed (D := D) z u eqv _ _ σ
  · exact split_component_fixed (D := D) z u eqv _ _ σ

#print axioms splitRatio_fixed
end
end Bridge434.Cech

