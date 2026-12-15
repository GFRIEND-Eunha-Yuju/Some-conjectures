import CechSplitCharts
import CechSplitFix
import CechSplitSigma

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem split_chart_match {K M : Type} [Field K] [Field M] [Algebra K M]
    [IsGalois K M] [FiniteDimensional K M]
    {S T : Scheme.{0}} (f : Spec (CommRingCat.of K) ⟶ S)
    {I : Type} (Y : I → Scheme.{0}) (a : (∐ Y) ⟶ S)
    {B : Type} [MulAction (M ≃ₐ[K] M) B] (b : I → B)
    (g : ∀ i, Spec (CommRingCat.of
      (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (b i)))) ⟶ Y i)
    (ho : ∀ i, g i ≫ Sigma.ι Y i ≫ a = affineMap K
      (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (b i))) ≫ f)
    (j : S ⟶ T)
    (hp : ∀ i, IsPullback (g i) (affineMap K
      (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (b i))))
      (Sigma.ι Y i ≫ a ≫ j) (f ≫ j)) :
    let L := fun i => IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (b i))
    ∀ u v, splitChart f Y a L g ho u = splitChart f Y a L g ho v →
      u.2 • b u.1 = v.2 • b v.1 := by
  intro L
  rintro ⟨i, σ⟩ ⟨k, τ⟩ h
  have e := congrArg (fun t : Spec (CommRingCat.of M) ⟶ splitSpace f a M =>
    t ≫ pullback.snd (affineMap K M) (pullback.fst f a) ≫ pullback.snd f a) h
  simp only [splitChart_snd] at e
  simp only [← Category.assoc] at e
  have hik : i = k := split_sigma_eq Y _ _ e
  subst k
  apply split_fix (b i) σ τ
  apply (hp i).hom_ext
  · exact (cancel_mono (Sigma.ι Y i)).mp e
  · simp only [Category.assoc, split_affine_trans, split_affine_over]

#print axioms split_chart_match
end Bridge434.Cech
