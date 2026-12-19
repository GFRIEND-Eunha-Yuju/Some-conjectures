import CechFamilyCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open Bridge434.Inertia
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {K L A : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [CommRing A] [Algebra (𝓞 K) A]
  {B U : Scheme.{0}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (q : U ⟶ B) (c : Spec (CommRingCat.of A) ⟶ U)
  (φ : A →ₐ[𝓞 K] L)

theorem family_branch (v : Place j) (hc : (c ≫ q) ≫ j = affineMap (𝓞 K) A)
    (S : Finset A) (hS : Algebra.adjoin (𝓞 K) (S : Set A) = ⊤)
    (p : Ideal (𝓞 L)) [p.IsPrime] (ho : p.LiesOver (basePrime j v.val).asIdeal)
    (he : p.ramificationIdx (𝓞 K) = 1)
    (hi : ∀ x, integralAt p (φ x)) :
    ∃ (Y : Scheme.{0}) (ψ : Y ⟶ U), Etale (ψ ≫ q) ∧ (∃ x, (ψ ≫ q) x = v.val) ∧
      ∃ g : Spec (CommRingCat.of L) ⟶ Y, g ≫ ψ = pointMap φ ≫ c ∧
        IsPullback g (affineMap K L) (ψ ≫ q ≫ j) (affineMap (𝓞 K) K) := by
  let w := witness_of_prime j S v.val φ p ho he (fun x _ => hi x)
  obtain ⟨s, _, f, hf, hv, hg⟩ := chart_above j (c ≫ q) S hc hS v.val w
  change 𝓞 L at s
  refine ⟨_, f ≫ c, by rw [Category.assoc]; exact hf, by rw [Category.assoc]; exact hv,
    pointMap (awayMap (F := L) (R := 𝓞 K) s), ?_, ?_⟩
  · rw [← Category.assoc]
    exact congrArg (fun k => k ≫ c) hg
  · have hb := recover_base (D := 𝓞 L) (F := L) s j (c ≫ q) hc φ f hg
    rw [Category.assoc, Category.assoc] at hb
    rw [Category.assoc, hb]
    exact branch_square K s

#print axioms family_branch
end
end Bridge434.Cech


