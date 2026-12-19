import WholePartrec

/-! # Descent of a general type target over a prescribed number field -/

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta.Geometry

namespace Positive.Whole

set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

/-- Descend the target over a number field containing `K`, keeping a surjective
comparison over the specified inclusion into `qbar` and a section for the search. -/
theorem descend_target_over (K : IntermediateField ℚ ℂ) [NumberField K]
    (W : SchFT qbar) [Smooth W.π] [IsProjective W.π]
    [GeometricallyIrreducible W.π] [IsIntegral W.X]
    (hd : 0 < topologicalKrullDim W.X) (hb : Big (canonical W.π)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : K ≤ F) (Y : SchFT F)
      (_ : Smooth Y.π) (_ : IsProper Y.π) (_ : GeometricallyIrreducible Y.π)
      (_ : IsIntegral Y.X) (_ : ProjectiveEmbedding Y.π) (b : W.X ⟶ Y.X) (_ : Surjective b),
      b ≫ Y.π = W.π ≫ Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom ∧
      0 < topologicalKrullDim Y.X ∧ HasSection Y.π := by
  obtain ⟨L, hL, X, hs, hp, hg, hi, e, b₀, _, sq₀, hdX, hbig⟩ := descend_target W hd hb
  let F := K ⊔ L
  have hF : NumberField F := inferInstanceAs (NumberField ↥(K ⊔ L))
  have hKF : K ≤ F := le_sup_left
  have hLF : L ≤ F := le_sup_right
  let u := Sp.map (IntermediateField.inclusion hLF).toRingHom
  let Y : SchFT F := X.baseChange u
  let p := (X.cart u).hom
  have sq : IsPullback p Y.π X.π (Sp.map (IntermediateField.inclusion hLF).toRingHom) :=
    (X.cart u).pb
  obtain ⟨hp', hs', hg', hi', hd', hsec⟩ := target_base sq hdX (hasSection_of_big e hbig)
  obtain ⟨b, hbp, hbπ⟩ := lift_base sq₀.w hLF sq
  -- Cancel the right square from the original descent rectangle, not the map `p`.
  have sq' : IsPullback b W.π Y.π (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) := by
    refine IsPullback.of_right ?_ hbπ sq
    have hc : (IntermediateField.inclusion (nf_le_qbar F)).toRingHom.comp
        (IntermediateField.inclusion hLF).toRingHom =
        (IntermediateField.inclusion (nf_le_qbar L)).toRingHom :=
      RingHom.ext fun _ ↦ rfl
    rw [hbp, ← Sp.map_comp, hc]
    exact sq₀
  have hv : Surjective (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) :=
    ⟨fun z ↦ ⟨IsLocalRing.closedPoint qbar, Subsingleton.elim _ z⟩⟩
  have hsurj : Surjective b := MorphismProperty.of_isPullback sq'.flip hv
  exact ⟨F, hF, hKF, Y, hs', hp', hg', hi', embeddingBase sq e, b, hsurj, hbπ, hd', hsec⟩

#print axioms descend_target_over

end Positive.Whole
