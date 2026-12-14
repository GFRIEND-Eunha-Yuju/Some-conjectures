import Mathlib

namespace Q476.Growth

open TopologicalSpace

/-- Local models on a subset of a Noetherian space admit a finite subcover.
    A model needs to work only on the part of its neighbourhood lying in U. -/
theorem finite_local_models {X : Type*} {M : Type*}
    [TopologicalSpace X] [NoetherianSpace X] {U : Set X} {works : M → X → Prop}
    (localModel : ∀ x ∈ U, ∃ m : M, ∃ W : Set X,
      IsOpen W ∧ x ∈ W ∧ ∀ y ∈ U, y ∈ W → works m y) :
    ∃ charts : Finset M, ∀ x ∈ U, ∃ m ∈ charts, works m x := by
  let valid (m : M) : Set X := {y | y ∈ U → works m y}
  have cover : U ⊆ ⋃ m : M, interior (valid m) := by
    intro x hx
    obtain ⟨m, W, hW, hxW, agrees⟩ := localModel x hx
    have subset : W ⊆ valid m := by
      intro y hyW hyU
      exact agrees y hyU hyW
    exact Set.mem_iUnion.mpr ⟨m, interior_maximal subset hW hxW⟩
  obtain ⟨charts, subcover⟩ := (NoetherianSpace.isCompact U).elim_finite_subcover
    (fun m => interior (valid m)) (fun _ => isOpen_interior) cover
  refine ⟨charts, ?_⟩
  intro x hx
  obtain ⟨m, h⟩ := Set.mem_iUnion.mp (subcover hx)
  obtain ⟨hm, hmValid⟩ := Set.mem_iUnion.mp h
  have applies : x ∈ U → works m x := interior_subset hmValid
  exact ⟨m, hm, applies hx⟩

end Q476.Growth
