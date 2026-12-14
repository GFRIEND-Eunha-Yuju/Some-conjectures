import Mathlib

namespace Q475

/-- A finite list of elements and a finitely generated space of coefficients
can be studied in a single finitely generated intermediate field. -/
theorem fg_function_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : Submodule K L) (hV : V.FG) {r : ℕ} (g : Fin r → L) :
    ∃ F : IntermediateField K L, F.FG ∧ (∀ j, g j ∈ F) ∧
      ∃ W : Submodule K F, W.FG ∧ ∀ x ∈ V, ∃ a ∈ W, (a : L) = x := by
  classical
  let : Module.Finite K V := Module.Finite.iff_fg.mpr hV
  obtain ⟨s, hs⟩ := hV
  let t := s ∪ Finset.univ.image g
  let F := IntermediateField.adjoin K (t : Set L)
  have hmem : V ≤ F.toSubalgebra.toSubmodule := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact IntermediateField.subset_adjoin K (t : Set L) (Finset.mem_union.mpr (Or.inl hx))
  let inclusion : V →ₗ[K] F :=
    { toFun := fun x => ⟨x.val, hmem x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨F, ⟨t, rfl⟩, ?_, inclusion.range, Submodule.fg_range inclusion, ?_⟩
  · intro j
    exact IntermediateField.subset_adjoin K (t : Set L)
      (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
  · intro x hx
    exact ⟨inclusion ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

end Q475
