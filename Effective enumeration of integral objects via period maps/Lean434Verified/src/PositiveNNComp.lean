import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Basic.Complex.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace Positive
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 2400
set_option backward.isDefEq.respectTransparency false

theorem nn_induction {W : Scheme.{0}} [IsAffine W]
    (π : W ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType π]
    (P : ∀ U : Scheme.{0}, (U ⟶ W) → Prop)
    (h₀ : ∀ (U : Scheme.{0}) [IsEmpty U] (j : U ⟶ W) [IsOpenImmersion j], P U j)
    (h₁ : ∀ (U : Scheme.{0}) [IsIntegral U] (j : U ⟶ W) [IsOpenImmersion j]
      [Smooth (j ≫ π)], P U j)
    (h₂ : ∀ (U V D : Scheme.{0}) (j : U ⟶ W) [IsOpenImmersion j]
      (i : V ⟶ U) (k : D ⟶ U) [IsOpenImmersion i] [IsOpenImmersion k]
      [QuasiCompact i] [QuasiCompact k] (e : IsColimit (BinaryCofan.mk i k)),
      P V (i ≫ j) → P D (k ≫ j) → P U j)
    (U : Scheme.{0}) (j : U ⟶ W) [IsOpenImmersion j] [Smooth (j ≫ π)] : P U j := by
  classical
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian W := {}
  have : NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  suffices aux : ∀ S : Closeds U, ∀ (Y : Scheme.{0}) (l : Y ⟶ U) [IsClosedImmersion l],
      Set.range l = (S : Set U) → ∀ (a : Y ⟶ W) [IsOpenImmersion a] [Smooth (a ≫ π)],
      P Y a from aux ⊤ U (𝟙 U) (by simp) j
  intro S
  apply wellFounded_lt.induction S
  · intro S ih
    intro Y l hl he a ha hs
    cases isEmpty_or_nonempty Y with
    | inl h => exact h₀ Y a
    | inr h =>
      by_cases hc : ConnectedSpace Y
      · have : IsIntegral Y := (a ≫ π).isIntegral_of_smooth
        exact h₁ Y a
      have hn := mt (connectedSpace_iff_clopen.mpr ∘ And.intro h) hc
      push Not at hn
      obtain ⟨s,hs',hne,hfull⟩ := hn
      let V : Y.Opens := ⟨s, hs'.isOpen⟩
      let D : Y.Opens := ⟨sᶜ, hs'.isClosed.isOpen_compl⟩
      have hv : IsClosedImmersion V.ι := .of_isPreimmersion _ (V.range_ι.symm ▸ hs'.isClosed)
      have hd : IsClosedImmersion D.ι := .of_isPreimmersion _ (D.range_ι.symm ▸ hs'.compl.isClosed)
      have hc' : IsCompl V D := by
        constructor
        · apply disjoint_iff.mpr
          ext x
          change (x ∈ s ∧ x ∉ s) ↔ False
          simp
        · apply codisjoint_iff.mpr
          ext x
          change (x ∈ s ∨ x ∉ s) ↔ True
          exact iff_true_intro (Classical.em _)
      obtain ⟨e⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl V.ι D.ι (by simpa using hc')
      have step (B : Y.Opens) [IsClosedImmersion B.ι] (hb : (B : Set Y) ≠ Set.univ) :
          P B (B.ι ≫ a) := by
        let T : Closeds U := ⟨Set.range (B.ι ≫ l), (B.ι ≫ l).isClosedEmbedding.isClosed_range⟩
        have ht : T < S := by
          change Set.range (B.ι ≫ l) ⊂ (S : Set U)
          rw [← he]
          refine ⟨?_, fun hsub => hb (Set.eq_univ_of_forall fun x => ?_)⟩
          · rintro _ ⟨x,rfl⟩
            exact ⟨B.ι x,rfl⟩
          · obtain ⟨z,hz⟩ := hsub ⟨x,rfl⟩
            have hz' : B.ι z = x := l.isClosedEmbedding.injective hz
            rw [← hz']
            exact z.property
        have : Smooth ((B.ι ≫ a) ≫ π) := by rw [Category.assoc]; infer_instance
        exact ih T ht B (B.ι ≫ l) rfl (B.ι ≫ a)
      exact h₂ Y V D a V.ι D.ι e (step V hfull) (step D (by simpa [D] using hne.ne_empty))

#print axioms nn_induction
end Positive
