import TestComponent53Stein
import PositiveNNNormal

/-! # The finite part of a smooth proper source is normal
Use clopen induction on the source, not an open immersion into the target.
In particular the fibres may have positive dimension. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open OAI.NumberTheory.Transcendence Positive
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 6000
namespace Positive.Whole.Component52
variable {U W : Scheme.{0}}

private theorem normal_affine_factor [IsAffine W] (π : W ⟶ Sp ℂ)
    [LocallyOfFiniteType π] (j : U ⟶ W) [QuasiCompact j] [QuasiSeparated j]
    [Smooth (j ≫ π)] : nnNormal j.normalization := by
  classical
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace j
  have : AlgebraicGeometry.IsNoetherian U := {}
  suffices aux : ∀ S : Closeds U, ∀ (Y : Scheme.{0}) (l : Y ⟶ U) [IsClosedImmersion l],
      Set.range l = (S : Set U) → ∀ (a : Y ⟶ W) [QuasiCompact a] [QuasiSeparated a]
      [Smooth (a ≫ π)], nnNormal a.normalization from aux ⊤ U (𝟙 U) (by simp) j
  intro S
  apply wellFounded_lt.induction S
  intro S ih Y l hl he a ha hq hs
  cases isEmpty_or_nonempty Y with
  | inl h => exact nn_empty a
  | inr h =>
    by_cases hc : ConnectedSpace Y
    · have : IsIntegral Y := (a ≫ π).isIntegral_of_smooth
      exact nn_affine a (nn_smooth_sections (a ≫ π))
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
        nnNormal (B.ι ≫ a).normalization := by
      let L : Closeds U := ⟨Set.range (B.ι ≫ l), (B.ι ≫ l).isClosedEmbedding.isClosed_range⟩
      have ht : L < S := by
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
      exact ih L ht B (B.ι ≫ l) rfl (B.ι ≫ a)
    exact nn_split a V.ι D.ι e (step V hfull) (step D (by simpa [D] using hne.ne_empty))

theorem normal_smooth_factor (π : W ⟶ Sp ℂ) [LocallyOfFiniteType π]
    (j : U ⟶ W) [QuasiCompact j] [QuasiSeparated j] [Smooth (j ≫ π)] :
    nnNormal j.normalization := by
  apply nn_local j
  intro V hV
  have : IsAffine V := hV
  have : Smooth (pullback.snd j V.ι ≫ V.ι ≫ π) := by
    rw [← pullback.condition_assoc]
    infer_instance
  exact normal_affine_factor (V.ι ≫ π) (pullback.snd j V.ι)

theorem normal_stein_target {A B : SchFT ℂ} [Smooth A.π] (v : A ⟶ B)
    [IsProper v.hom] (hl : IntegralLLP v.hom) : nnNormal B.X := by
  have : Smooth (v.hom ≫ B.π) := by rw [v.over]; infer_instance
  have := (IntegralLLP.iff_isIso _).mp hl
  exact nn_iso v.hom.fromNormalization (normal_smooth_factor B.π v.hom)

#print axioms normal_smooth_factor
#print axioms normal_stein_target
end Positive.Whole.Component52
end
