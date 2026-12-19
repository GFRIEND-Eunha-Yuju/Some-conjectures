import CechSplitDescent
import CechSplitJoint
import CechSplitMatch

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IntermediateField
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2300
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {K M : Type} [Field K] [Field M] [Algebra K M] [NumberField K]
  [IsGalois K M] [FiniteDimensional K M]
  {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {x : Spec (CommRingCat.of M) ⟶ D.U} (c : Twist K D x)
  {I B : Type} [MulAction (M ≃ₐ[K] M) B]

theorem split_arrow (f : Spec (CommRingCat.of K) ⟶ S)
    (j : S ⟶ Spec (CommRingCat.of (𝓞 K))) [Mono j]
    (hf : f ≫ j = affineMap (𝓞 K) K)
    (Y : I → Scheme.{0}) (a : (∐ Y) ⟶ S) [Etale a] (obj : (∐ Y) ⟶ D.U)
    (b : I → B) (r : B → {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
    (hr : ∀ σ y, r (σ • y) = c.move σ (r y))
    (h : ∀ i, ∃ g : Spec (CommRingCat.of
          (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (b i)))) ⟶ Y i,
        affineMap (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (b i))) M ≫
          g ≫ Sigma.ι Y i ≫ obj = (r (b i)).val ≫ D.s ∧
        IsPullback g (affineMap K (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (b i))))
          (Sigma.ι Y i ≫ a ≫ j) (affineMap (𝓞 K) K)) :
    ∃ z : splitSpace f a M ⟶ D.R,
      z ≫ D.s = pullback.snd (affineMap K M) (pullback.fst f a) ≫ pullback.snd f a ≫ obj ∧
      ∃ ht : z ≫ D.t = pullback.fst (affineMap K M) (pullback.fst f a) ≫ x,
      ∀ σ : M ≃ₐ[K] M, D.join (galoisPair (pullback.fst f a) σ ≫ z)
        (pullback.fst (affineMap K M) (pullback.fst f a) ≫ c.arrow σ)
        (by
          have e : galoisPair (pullback.fst f a) σ ≫
              pullback.fst (affineMap K M) (pullback.fst f a) =
              pullback.fst (affineMap K M) (pullback.fst f a) ≫
                Spec.map (CommRingCat.ofHom σ.toRingHom) := galoisPair_fst _ σ
          rw [Category.assoc, ht, ← Category.assoc, e, Category.assoc,
            Category.assoc, c.source]) = z := by
  let L := fun i => fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (b i))
  choose g hg hp using h
  have hp' (i : I) : IsPullback (g i) (affineMap K (L i))
      (Sigma.ι Y i ≫ a ≫ j) (f ≫ j) := by
    rw [hf]
    exact hp i
  have ho (i : I) : g i ≫ Sigma.ι Y i ≫ a = affineMap K (L i) ≫ f := by
    apply (cancel_mono j).mp
    simpa only [Category.assoc] using (hp' i).w
  refine c.split_descent b r hr (pullback.fst (affineMap K M) (pullback.fst f a))
    (splitChart f Y a L g ho) (splitChart_fst f Y a L g ho)
    (split_joint f Y a L g ho j hp') (split_chart_match f Y a b g ho j hp')
    _ ?_ (galoisPair (pullback.fst f a)) (fun σ => galoisPair_fst _ σ)
    (splitChart_galois f Y a L g ho)
  intro w
  rw [splitChart_snd_assoc, hr, c.move_source]
  exact congrArg (fun q : Spec (CommRingCat.of M) ⟶ D.U =>
    Spec.map (CommRingCat.ofHom w.2.toRingHom) ≫ q) (hg w.1)

#print axioms split_arrow
end
end Bridge434.Cech.Twist
