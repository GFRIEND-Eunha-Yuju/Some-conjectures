import CechSplitArrow
import CechTwistCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open OAI.NumberTheory.Transcendence.Arith Bridge434.Inertia Q478.Forms IntermediateField
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2300
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M]
  [Algebra K M] [IsGalois K M] (s : List (𝓞 K))
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {x : Spec (CommRingCat.of M) ⟶ D.U} (c : Twist K D x)
  {B : Type} [MulAction (M ≃ₐ[K] M) B]
  (r : B → {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  (hr : ∀ σ b, r (σ • b) = c.move σ (r b))
  {A : Type} [CommRing A] [Algebra (𝓞 K) A]
  (i : D.U ≅ Spec (CommRingCat.of A))
  (hi : i.hom ≫ affineMap (𝓞 K) A = D.p ≫ (placeOpen K s).ι)
  (hx : x ≫ D.p ≫ (placeOpen K s).ι = affineMap (𝓞 K) M)

include hi hx in
theorem split_cover_of_sheets (f : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (hf : f ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (hs : ∃ a ∈ s, a ≠ 0)
    (l : List A) (hl : Algebra.adjoin (𝓞 K) {a | a ∈ l} = ⊤)
    (h : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
      ∃ b : B, ∃ (p : Ideal (𝓞 (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b))))
        (_ : p.IsPrime), p.LiesOver v.asIdeal ∧ p.ramificationIdx (𝓞 K) = 1 ∧
        ∀ z ∈ (l.map (c.sourceSheets r hr i.hom)).map (sheetEvaluation K M b), integralAt p z) :
    ∃ (W : Scheme.{0}) (a : W ⟶ (placeOpen K s).toScheme) (obj : W ⟶ D.U),
      Etale a ∧ Surjective a ∧ obj ≫ D.p = a ∧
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
  obtain ⟨I, b, Y, a, obj, he, hs', ho, hb⟩ :=
    cover_of_sheets s c r hr i hi hx hs l hl h
  exact ⟨∐ Y, a, obj, he, hs', ho,
    c.split_arrow f (placeOpen K s).ι hf Y a obj (fun t => b t.val) r hr hb⟩

#print axioms split_cover_of_sheets
end
end Bridge434.Cech.Twist
