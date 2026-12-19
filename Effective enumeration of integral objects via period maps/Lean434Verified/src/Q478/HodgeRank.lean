import Mathlib.Topology.Separation.Hausdorff

namespace Q478.Hodge

/-- The trace of the restriction of a projection is a continuous function
with finitely many possible values. Its trace-rank identity is an input. -/
theorem rank_neighbourhood {X K I : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [T1Space K] [Finite I]
    {rank : X → I} {value : I → K} (hinj : Function.Injective value)
    {tr : X → K} (hc : Continuous tr) (ht : ∀ x, tr x = value (rank x))
    (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, rank y = rank x := by
  have hf : (value '' {i | i ≠ rank x}).Finite :=
    (Set.toFinite _).image value
  refine ⟨tr ⁻¹' (value '' {i | i ≠ rank x})ᶜ,
    hf.isClosed.isOpen_compl.preimage hc, ?_, ?_⟩
  · rintro ⟨i, hi, he⟩
    exact hi (hinj (he.trans (ht x)))
  · intro y hy
    by_contra hne
    exact hy ⟨rank y, hne, (ht y).symm⟩

end Q478.Hodge
