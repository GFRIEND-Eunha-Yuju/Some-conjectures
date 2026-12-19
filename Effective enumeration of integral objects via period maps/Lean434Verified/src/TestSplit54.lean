import TestSplit53Lift

/-! # The reduced strict transform and the two equivariant projections

Take the reduced closure in the fibre product, not the reduction of the
whole fibre product. The latter can retain vertical components. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated Strict46
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split54
open AtlasAction Scheme.IdealSheafData
variable {S X Z M P T W : Scheme.{0}}

/-- Only the given open must be reduced, not the surrounding fibre product. -/
theorem reduced_closure (U : P.Opens) [AlgebraicGeometry.IsReduced U.toScheme] :
    ∃ (T : Scheme.{0}) (j : T ⟶ P), IsClosedImmersion j ∧ AlgebraicGeometry.IsReduced T ∧
      range j = closure (U : Set P) ∧ IsIso (j ∣_ U) ∧ Dense ((j ⁻¹ᵁ U : T.Opens) : Set T) := by
  let I := vanishingIdeal (X := P) ⟨closure (U : Set P),isClosed_closure⟩
  let j := I.subschemeι
  have hr : range j = closure (U : Set P) :=
    I.range_subschemeι.trans (coe_support_vanishingIdeal _)
  have sub : (U : Set P) ⊆ range j := by rw [hr]; exact subset_closure
  have : Surjective (j ∣_ U) := by
    constructor
    rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := sub hz
    exact ⟨⟨x,hz⟩,Subtype.ext (morphismRestrict_base_coe j U _)⟩
  refine ⟨_,j,inferInstance,inferInstance,hr,isIso_of_isClosedImmersion_of_surjective _,?_⟩
  intro x
  change x ∈ closure (j ⁻¹' (U : Set P))
  rw [j.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset sub,← hr]
  exact ⟨x,rfl⟩

/-- Properness and the section over a dense open give surjectivity, including
    points outside the chosen open. -/
theorem surj_of_iso (q : T ⟶ Z) [IsProper q] {O : Z.Opens} [IsIso (q ∣_ O)]
    (d : Dense (O : Set Z)) : Surjective q := by
  have sub : (O : Set Z) ⊆ range q := by
    intro x hx
    obtain ⟨y,hy⟩ := (q ∣_ O).surjective ⟨x,hx⟩
    refine ⟨(q ⁻¹ᵁ O).ι y,?_⟩
    change ((q ⁻¹ᵁ O).ι ≫ q) y = x
    rw [← morphismRestrict_ι]
    exact congrArg O.ι hy
  exact ⟨fun x ↦ closure_minimal sub q.isClosedMap.isClosed_range (d x)⟩

/-- Extract the reduced component closure of a projective map over a dense
    open where it is an isomorphism. -/
theorem strict_closure (r : P ⟶ Z) [IsProjective r] {O : Z.Opens} [IsIso (r ∣_ O)]
    [AlgebraicGeometry.IsReduced O.toScheme] (d : Dense (O : Set Z)) :
    ∃ (T : Scheme.{0}) (j : T ⟶ P), IsClosedImmersion j ∧ AlgebraicGeometry.IsReduced T ∧
      range j = closure ((r ⁻¹ᵁ O : P.Opens) : Set P) ∧
      IsProjective (j ≫ r) ∧ Surjective (j ≫ r) ∧ IsIso ((j ≫ r) ∣_ O) ∧
      Dense (((j ≫ r) ⁻¹ᵁ O : T.Opens) : Set T) := by
  have := isReduced_of_isOpenImmersion (r ∣_ O)
  obtain ⟨Y,j,hj,red,hr,iso,hd⟩ := reduced_closure (r ⁻¹ᵁ O)
  have := IsProjective.of_isClosedImmersion j
  have pr := IsProjective.comp j r
  have := IsProjective.isProper (j ≫ r)
  have hi : IsIso ((j ≫ r) ∣_ O) := by
    rw [morphismRestrict_comp]; exact IsIso.comp_isIso' iso inferInstance
  exact ⟨_,j,hj,red,hr,pr,surj_of_iso (j ≫ r) d,hi,hd⟩

end Positive.Whole.Split54
end
