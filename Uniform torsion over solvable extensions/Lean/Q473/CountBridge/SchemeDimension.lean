import Q473.CountBridge.Dimension

open AlgebraicGeometry CategoryTheory Q473.Height

namespace Q473.CountBridge

/-- The scheme fiber and the subspace of points over x have the same dimension. -/
theorem dim_schemeFiber_eq {E B : Scheme} (p : E ⟶ B) (x : B) :
    topologicalKrullDim (p.fiber x) = topologicalKrullDim {y : E // p y = x} :=
  IsHomeomorph.topologicalKrullDim_eq (p.fiberHomeo x) (p.fiberHomeo x).isHomeomorph

/-- An irreducible scheme fiber gives an irreducible subspace of the total space. -/
theorem irreducible_topologicalFiber {E B : Scheme} (p : E ⟶ B) (x : B)
    [IrreducibleSpace (p.fiber x)] : IrreducibleSpace {y : E // p y = x} := by
  have h : IsIrreducible (p ⁻¹' ({x} : Set B)) := by
    rw [← p.range_fiberι, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (p.fiberι x).continuous.continuousOn
  exact Subtype.irreducibleSpace h

open CategoryTheory.Limits

/-- For a geometric point, take T to be the spectrum of the chosen field. The
range of the first projection contains the full topological fiber over g t. -/
theorem dim_lt_schemePullback {E B T : Scheme} (p : E ⟶ B) (g : T ⟶ B) (t : T)
    [IrreducibleSpace (pullback p g : Scheme)] {Z : Set E} (hZ : IsClosed Z)
    (hx : g t ∉ wholeFiberLocus p Z) {n : ℕ}
    (hdim : topologicalKrullDim (pullback p g : Scheme) = n) :
    topologicalKrullDim ((pullback.fst p g) ⁻¹' Z) <
      topologicalKrullDim (pullback p g : Scheme) := by
  refine dim_lt_of_closed_pullback (pullback.fst p g).continuous hZ ?_ hdim
  by_contra h
  apply hx
  apply mem_wholeFiberLocus_iff.mpr
  intro y hy
  have hmem : y ∈ Set.range (pullback.fst p g) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨t, hy.symm⟩
  obtain ⟨z, rfl⟩ := hmem
  by_contra hz
  exact h ⟨z, hz⟩

end Q473.CountBridge
