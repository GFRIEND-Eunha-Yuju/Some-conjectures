import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.LocallyClosed

/-! # §3.1: closed supports on a reduced scheme

The closed supports of `closure O` and the complement of `O` may overlap on the frontier.
On each of the two pieces away from the frontier, the corresponding immersion is an
isomorphism and the other has empty preimage.
-/

open AlgebraicGeometry CategoryTheory

namespace Positive.Whole

universe u
variable {Z C : Scheme.{u}}

/-- A closed immersion that covers an open of a reduced scheme is an isomorphism there. -/
theorem isIso_restrict_of_subset_range [AlgebraicGeometry.IsReduced Z] (i : C ⟶ Z)
    [IsClosedImmersion i] (U : Z.Opens) (h : (U : Set Z) ⊆ Set.range i) :
    IsIso (i ∣_ U) := by
  have : Surjective (i ∣_ U) := by
    constructor
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := h hz
    exact ⟨⟨x, hz⟩, Subtype.ext (morphismRestrict_base_coe i U _)⟩
  exact isIso_of_isClosedImmersion_of_surjective (i ∣_ U)

/-- This direction needs neither reducedness nor a closed immersion. -/
theorem preimage_eq_bot_of_disjoint_range (i : C ⟶ Z) (U : Z.Opens)
    (h : Disjoint (U : Set Z) (Set.range i)) : i ⁻¹ᵁ U = ⊥ := by
  apply TopologicalSpace.Opens.ext
  change i ⁻¹' (U : Set Z) = ∅
  exact Set.preimage_eq_empty_iff.mpr h

/-- Realize a given closed set by the subscheme of its vanishing ideal sheaf. -/
theorem exists_closedImmersion_range (F : Set Z) (hF : IsClosed F) :
    ∃ (C : Scheme.{u}) (i : C ⟶ Z), IsClosedImmersion i ∧ Set.range i = F := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := Z) ⟨F, hF⟩
  exact ⟨I.subscheme, I.subschemeι, inferInstance,
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)⟩

/-- The open exterior of `O`, as opposed to the full closed complement. -/
abbrev outsideClosure (O : Z.Opens) : Z.Opens :=
  ⟨(closure (O : Set Z))ᶜ, isClosed_closure.isOpen_compl⟩

/-- The two closed supports and their restrictions on both pieces of the dense open. -/
theorem exists_support_pair [AlgebraicGeometry.IsReduced Z] (O : Z.Opens) :
    ∃ (C C' : Scheme.{u}) (i : C ⟶ Z) (i' : C' ⟶ Z),
      IsClosedImmersion i ∧ IsClosedImmersion i' ∧
      Set.range i = closure (O : Set Z) ∧ Set.range i' = (O : Set Z)ᶜ ∧
      IsIso (i ∣_ O) ∧ IsIso (i' ∣_ outsideClosure O) ∧
      i ⁻¹ᵁ outsideClosure O = ⊥ ∧ i' ⁻¹ᵁ O = ⊥ ∧
      Dense ((O ⊔ outsideClosure O : Z.Opens) : Set Z) := by
  obtain ⟨C, i, hi, hr⟩ := exists_closedImmersion_range (closure (O : Set Z)) isClosed_closure
  obtain ⟨C', i', hi', hr'⟩ := exists_closedImmersion_range (O : Set Z)ᶜ O.isOpen.isClosed_compl
  refine ⟨C, C', i, i', hi, hi', hr, hr', ?_, ?_, ?_, ?_, ?_⟩
  · apply isIso_restrict_of_subset_range
    rw [hr]
    exact subset_closure
  · apply isIso_restrict_of_subset_range
    rw [hr']
    exact Set.compl_subset_compl.mpr subset_closure
  · apply preimage_eq_bot_of_disjoint_range
    rw [hr]
    exact disjoint_compl_left
  · apply preimage_eq_bot_of_disjoint_range
    rw [hr']
    exact disjoint_compl_right
  · change Dense ((O : Set Z) ∪ (closure (O : Set Z))ᶜ)
    rw [← coborder_eq_union_closure_compl]
    exact dense_coborder

#print axioms isIso_restrict_of_subset_range
#print axioms preimage_eq_bot_of_disjoint_range
#print axioms exists_closedImmersion_range
#print axioms outsideClosure
#print axioms exists_support_pair

end Positive.Whole
