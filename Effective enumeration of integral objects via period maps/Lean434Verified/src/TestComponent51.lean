import TestProgram48
import TestStrict46Geometry
import WholeDisjoint
import WholeExtendEtale

/-! # Extending an arithmetic modification from a clopen component

The complement is left unchanged. In particular the verification that the
modification is projective and generically an isomorphism takes place over
all components, not just over the chosen locus supporting a patch. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry Q478.External
open Set
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Whole.Component51
variable {X Y Z : Scheme.{0}}

private theorem iso_over_image (j : Y ⟶ Z) [IsOpenImmersion j] (U : Z.Opens)
    (hu : (U : Set Z) ⊆ range j) : IsIso (j ∣_ U) := by
  refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ?_⟩
  rw [surjective_iff]
  intro x
  change x ∈ range (j ∣_ U)
  rw [range_fst_of_isPullback (isPullback_morphismRestrict j U)]
  exact hu x.property

/-- The disjoint sum with the identity on the complement is an honest
projective modification. The output open contains the image of the input open. -/
theorem extend_geom (p : X ⟶ Y) [IsProjective p] (j : Y ⟶ Z) [IsOpenImmersion j]
    [IsClosedImmersion j] (O : Y.Opens) (hd : Dense (O : Set Y)) (hi : IsIso (p ∣_ O))
    (W : Z.Opens) (hw : (W : Set Z) = (range j)ᶜ) :
    IsProjective (coprod.desc (p ≫ j) W.ι) ∧ Dense (↑(j ''ᵁ O ⊔ W) : Set Z) ∧
      IsIso ((coprod.desc (p ≫ j) W.ι) ∣_ (j ''ᵁ O ⊔ W)) := by
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp p j
  have := IsClosedImmersion.of_isPreimmersion W.ι (by rw [W.range_ι,hw]; exact j.isOpenMap.isOpen_range.isClosed_compl)
  have := IsProjective.of_isClosedImmersion W.ι
  refine ⟨TheoremSix.Isolated.Strict46.projective_sum _ _,?_,?_⟩
  · intro z
    by_cases hz : z ∈ range j
    · obtain ⟨y,rfl⟩ := hz
      apply closure_mono (show j '' (O : Set Y) ⊆ (↑(j ''ᵁ O ⊔ W) : Set Z) from
        fun _ h ↦ Or.inl h)
      exact image_closure_subset_closure_image j.continuous ⟨y,hd y,rfl⟩
    · exact subset_closure (Or.inr (show z ∈ (W : Set Z) by rw [hw]; exact hz))
  · have hu : (↑(j ''ᵁ O) : Set Z) ⊆ range j := by rw [Scheme.Hom.coe_image]; exact image_subset_range ..
    have := iso_over_image j (j ''ᵁ O) hu
    have : IsIso ((p ≫ j) ∣_ (j ''ᵁ O)) := by
      rw [morphismRestrict_comp]
      have : IsIso (p ∣_ (j ⁻¹ᵁ (j ''ᵁ O))) := by rw [j.preimage_image_eq]; exact hi
      infer_instance
    have := iso_over_image W.ι W (by rw [W.range_ι])
    apply isIso_coprod_desc_restrict_sup
    · rw [hw]; exact Set.disjoint_left.mpr fun _ ⟨x,he⟩ h ↦ h ⟨p x,he⟩
    · rw [W.range_ι,hw]; exact Set.disjoint_left.mpr fun _ h h' ↦ h (hu h')

end Positive.Whole.Component51
end
