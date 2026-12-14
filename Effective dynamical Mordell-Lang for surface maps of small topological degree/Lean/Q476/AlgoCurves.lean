import Q476.CurveNormalization

namespace Q476.Algo

open TopologicalSpace

variable {Y : Type*} [TopologicalSpace Y] [T1Space Y]

/-- Transfer the dimension bound on the subtype to closed sets in the ambient space. -/
theorem curve_proper_finite (C : Set Y) [IrreducibleSpace C] [NoetherianSpace C]
    (dim : topologicalKrullDim C ≤ 1) (S : Set Y) (sub : S ⊆ C)
    (closed : IsClosed S) (proper : S ≠ C) : S.Finite := by
  have strict : (Subtype.val : C → Y) ⁻¹' S ≠ Set.univ := by
    intro whole
    apply proper
    refine Set.Subset.antisymm sub ?_
    intro y hy
    change (⟨y, hy⟩ : C) ∈ (Subtype.val : C → Y) ⁻¹' S
    rw [whole]
    exact Set.mem_univ _
  have finite := CurveNormalization.finite_of_proper_closed dim
    (closed.preimage continuous_subtype_val) strict
  apply (finite.image (Subtype.val : C → Y)).subset
  exact fun y hy => ⟨⟨y, sub hy⟩, hy, rfl⟩

/-- A finite irreducible subspace of a T1 space is a singleton. -/
theorem curve_subsingleton_or_infinite (C : Set Y) [IrreducibleSpace C] :
    C.Subsingleton ∨ C.Infinite := by
  by_cases finite : C.Finite
  · left
    letI : Fintype C := finite.fintype
    letI : DiscreteTopology C :=
      DiscreteTopology.of_finite_of_isClosed_singleton (fun _ => isClosed_singleton)
    have one := (IrreducibleSpace.isIrreducible_univ C).2.subsingleton
    intro x hx y hy
    exact congrArg Subtype.val
      (one (Set.mem_univ (⟨x, hx⟩ : C)) (Set.mem_univ (⟨y, hy⟩ : C)))
  · exact Or.inr finite

end Q476.Algo
