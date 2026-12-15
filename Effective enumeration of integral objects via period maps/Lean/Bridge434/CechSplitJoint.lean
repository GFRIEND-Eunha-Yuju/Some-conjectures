import CechSplitCharts
import EtaleSplitSpec
import CechSplitSigma

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {K M : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  {S T : Scheme.{0}} (f : Spec (CommRingCat.of K) ⟶ S)
  {I : Type} (Y : I → Scheme.{0}) (a : (∐ Y) ⟶ S)
  (L : I → IntermediateField K M) (g : ∀ i, Spec (CommRingCat.of (L i)) ⟶ Y i)
  (ho : ∀ i, g i ≫ Sigma.ι Y i ≫ a = affineMap K (L i) ≫ f)

theorem split_joint (j : S ⟶ T)
    (hp : ∀ i, IsPullback (g i) (affineMap K (L i)) (Sigma.ι Y i ≫ a ≫ j) (f ≫ j)) :
    ∀ y : splitSpace f a M, ∃ i, ∃ t, splitChart f Y a L g ho i t = y := by
  intro y
  let u := (splitSpace f a M).fromSpecResidueField y
  let p := u ≫ pullback.fst (affineMap K M) (pullback.fst f a)
  let w := u ≫ pullback.snd (affineMap K M) (pullback.fst f a) ≫ pullback.snd f a
  obtain ⟨i, z, hz⟩ := split_sigma Y w
  have he : z ≫ Sigma.ι Y i ≫ a ≫ j = (p ≫ affineMap K M) ≫ f ≫ j := by
    have hw : w ≫ a = p ≫ affineMap K M ≫ f := split_over f a u
    rw [← Category.assoc, hz, ← Category.assoc, hw]
    simp only [Category.assoc]
  let l := (hp i).lift z (p ≫ affineMap K M) he
  have hl : l ≫ g i = z := (hp i).lift_fst _ _ _
  have hb : l ≫ affineMap K (L i) = p ≫ affineMap K M := (hp i).lift_snd _ _ _
  obtain ⟨σ, hσ⟩ := galois_intermediate_lifts (L i) p l hb.symm
  have hu : p ≫ splitChart f Y a L g ho (i, σ) = u := by
    apply split_hom_ext f a
    · rw [Category.assoc, splitChart_fst, Category.comp_id]
    · rw [Category.assoc, splitChart_snd]
      have e : l ≫ g i ≫ Sigma.ι Y i = w := by rw [← Category.assoc, hl, hz]
      rw [hσ] at e
      simpa only [Category.assoc, affineMap, w] using e
  refine ⟨(i, σ), p default, ?_⟩
  rw [← Scheme.Hom.comp_apply, hu]
  exact (splitSpace f a M).fromSpecResidueField_apply y _

#print axioms split_joint
end Bridge434.Cech
