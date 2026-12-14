import Mathlib.Topology.KrullDimension
import Q473.Height.Slices

open Order TopologicalSpace Topology Q473.Height

namespace Q473.CountBridge

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every chain in the source extends by the whole irreducible target. -/
theorem dim_lt_of_inducing [IrreducibleSpace X] {f : Y → X} (hf : IsInducing f)
    {Z : Set X} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) (hr : Set.range f ⊆ Z)
    {n : ℕ} (hdim : topologicalKrullDim X = n) :
    topologicalKrullDim Y < topologicalKrullDim X := by
  rw [hdim]
  apply Order.krullDim_lt_coe_iff.mpr
  intro p
  let whole : IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hlt (s : IrreducibleCloseds Y) :
      IrreducibleCloseds.map f hf.continuous s < whole := by
    refine lt_of_le_not_ge (Set.subset_univ _) ?_
    intro h
    apply hne
    apply Set.eq_univ_of_univ_subset
    exact Set.Subset.trans h (closure_minimal
      (Set.Subset.trans (Set.image_subset_range f _) hr) hZ)
  let q := p.map _ (IrreducibleCloseds.map_strictMono_of_isInducing hf)
  have hb : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    Order.LTSeries.length_le_krullDim (q.snoc whole (hlt p.last))
  rw [hdim, Nat.cast_le] at hb
  exact hb

theorem dim_lt_of_closed [IrreducibleSpace X] {Z : Set X} (hZ : IsClosed Z)
    (hne : Z ≠ Set.univ) {n : ℕ} (hdim : topologicalKrullDim X = n) :
    topologicalKrullDim Z < topologicalKrullDim X :=
  dim_lt_of_inducing (f := fun z : Z => (z : X)) IsInducing.subtypeVal hZ hne
    (by rintro _ ⟨z, rfl⟩; exact z.property) hdim

theorem dim_lt_of_closedEmbedding [IrreducibleSpace X] {f : Y → X}
    (hf : IsClosedEmbedding f) (hne : Set.range f ≠ Set.univ)
    {n : ℕ} (hdim : topologicalKrullDim X = n) :
    topologicalKrullDim Y < topologicalKrullDim X :=
  dim_lt_of_inducing hf.isEmbedding.isInducing hf.isClosed_range hne (Set.Subset.refl _) hdim

theorem dim_lt_of_closed_finite [IrreducibleSpace X]
    [FiniteDimensionalOrder (IrreducibleCloseds X)]
    {Z : Set X} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) :
    topologicalKrullDim Z < topologicalKrullDim X :=
  dim_lt_of_closed hZ hne
    (Order.krullDim_eq_length_of_finiteDimensionalOrder (α := IrreducibleCloseds X))

/-- The inverse image on a geometric fiber is proper as soon as one fiber point
misses the closed set. This also applies to a geometric fiber over a field extension. -/
theorem dim_lt_of_closed_pullback [IrreducibleSpace X] {f : X → Y}
    (hf : Continuous f) {Z : Set Y} (hZ : IsClosed Z) (hmiss : ∃ x, f x ∉ Z)
    {n : ℕ} (hdim : topologicalKrullDim X = n) :
    topologicalKrullDim (f ⁻¹' Z) < topologicalKrullDim X := by
  apply dim_lt_of_closed (hZ.preimage hf) _ hdim
  obtain ⟨x, hx⟩ := hmiss
  exact fun he => hx (show x ∈ f ⁻¹' Z from he.symm ▸ Set.mem_univ x)

/-- Restrict the last-coordinate projection to the complement of the whole-fiber
locus. No topology on the parameter set or rationality of the witness is needed. -/
theorem dim_lt_fiber {B : Type*} {p : X → B} {x : B} {Z : Set X}
    [IrreducibleSpace {y : X // p y = x}]
    (hZ : IsClosed Z) (hx : x ∉ wholeFiberLocus p Z)
    {n : ℕ} (hdim : topologicalKrullDim {y : X // p y = x} = n) :
    topologicalKrullDim {y : {z : X // p z = x} // y.val ∈ Z} <
      topologicalKrullDim {y : X // p y = x} := by
  refine dim_lt_of_closed_pullback (f := fun y : {z : X // p z = x} => y.val)
    continuous_subtype_val hZ ?_ hdim
  by_contra h
  apply hx
  apply mem_wholeFiberLocus_iff.mpr
  intro y hy
  by_contra hyZ
  exact h ⟨⟨y, hy⟩, hyZ⟩

open AlgebraicGeometry CategoryTheory

/-- The same drop on the actual scheme fiber. The omitted point lifts along the
fiber inclusion, even if its residue field is larger than the prefix field. -/
theorem dim_lt_schemeFiber {E B : Scheme} (p : E ⟶ B) (x : B)
    [IrreducibleSpace (p.fiber x)] {Z : Set E} (hZ : IsClosed Z)
    (hx : x ∉ wholeFiberLocus p Z) {n : ℕ} (hdim : topologicalKrullDim (p.fiber x) = n) :
    topologicalKrullDim ((p.fiberι x) ⁻¹' Z) < topologicalKrullDim (p.fiber x) := by
  refine dim_lt_of_closed_pullback (p.fiberι x).continuous hZ ?_ hdim
  by_contra h
  apply hx
  apply mem_wholeFiberLocus_iff.mpr
  intro y hy
  have hmem : y ∈ Set.range (p.fiberι x) := by
    rw [p.range_fiberι]
    exact hy
  obtain ⟨z, rfl⟩ := hmem
  by_contra hz
  exact h ⟨z, hz⟩

end Q473.CountBridge
