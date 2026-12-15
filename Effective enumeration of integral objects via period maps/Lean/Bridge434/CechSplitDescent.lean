import CechSplitGlue
import CechSplitEpi
import CechTwist
import GaloisMatchDiag

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {S X : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {x : Spec (CommRingCat.of M) ⟶ D.U} (c : Twist K D x)
  {I B : Type} [MulAction (M ≃ₐ[K] M) B]
  (b : I → B) (r : B → {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  (hr : ∀ σ y, r (σ • y) = c.move σ (r y))
  (p : X ⟶ Spec (CommRingCat.of M)) [Etale p]
  (s : I × (M ≃ₐ[K] M) → (Spec (CommRingCat.of M) ⟶ X))
  (hs : ∀ i, s i ≫ p = 𝟙 _) (hc : ∀ y : X, ∃ i, ∃ t, s i t = y)

include hs hc hr in
theorem split_descent
    (he : ∀ i j, s i = s j → i.2 • b i.1 = j.2 • b j.1)
    (y : X ⟶ D.U) (hy : ∀ i, s i ≫ y = (r (i.2 • b i.1)).val ≫ D.s)
    (k : (M ≃ₐ[K] M) → (X ⟶ X))
    (hk : ∀ σ, k σ ≫ p = p ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    (ht : ∀ i σ τ, s (i, σ * τ) ≫ k σ =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ s (i, τ)) :
    ∃ z : X ⟶ D.R, z ≫ D.s = y ∧ ∃ h : z ≫ D.t = p ≫ x,
      ∀ σ, D.join (k σ ≫ z) (p ≫ c.arrow σ)
        (by rw [Category.assoc, h, ← Category.assoc, hk, Category.assoc,
          Category.assoc, c.source]) = z := by
  let R := fun i : I × (M ≃ₐ[K] M) => (r (i.2 • b i.1)).val
  have hR (i j : I × (M ≃ₐ[K] M)) (W : Scheme.{0})
      (u v : W ⟶ Spec (CommRingCat.of M)) (e : u ≫ s i = v ≫ s j) :
      u ≫ R i = v ≫ R j := by
    have huv : u = v := by
      simpa only [Category.assoc, hs, Category.comp_id] using congrArg (fun f => f ≫ p) e
    subst v
    apply Q478.GaloisMatch.eq_of_fromSpecResidueField _ _ D.t
    · simp only [R, Category.assoc]
      rw [(r (i.2 • b i.1)).property, (r (j.2 • b j.1)).property]
    intro w
    haveI : Nonempty W := ⟨w⟩
    haveI := split_epi u
    have heq := he i j ((cancel_epi u).mp e)
    simp only [R, heq]
  obtain ⟨z, hz, _⟩ := split_glue p s hs hc R hR
  have hzt : z ≫ D.t = p ≫ x := by
    apply split_ext p s hs hc
    intro i
    rw [← Category.assoc, hz, ← Category.assoc, hs, Category.id_comp]
    exact (r _).property
  refine ⟨z, ?_, hzt, ?_⟩
  · apply split_ext p s hs hc
    intro i
    rw [← Category.assoc, hz, hy]
  intro σ
  apply split_ext p s hs hc
  rintro ⟨i, τ⟩
  obtain ⟨υ, rfl⟩ : ∃ υ, τ = σ * υ := ⟨σ⁻¹ * τ, by rw [mul_inv_cancel_left]⟩
  rw [D.pre_join, hz]
  dsimp only [R]
  rw [mul_smul, hr]
  apply Datum.join_congr (D := D)
  · rw [← Category.assoc, ht, Category.assoc, hz]
  · rw [← Category.assoc, hs, Category.id_comp]

#print axioms split_descent
end
end Bridge434.Cech.Twist
