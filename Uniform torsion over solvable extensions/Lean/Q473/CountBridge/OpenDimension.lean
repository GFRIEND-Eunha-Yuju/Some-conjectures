import Mathlib.Topology.KrullDimension

open Order TopologicalSpace Topology

namespace Q473.CountBridge

universe u

/-- A chart through a point of an irreducible closed set preserves its coheight.
The family of charts need not be finite or indexed in advance. -/
theorem dim_le_of_open_charts {X : Type u} [TopologicalSpace X] {d : ℕ}
    (h : ∀ x : X, ∃ (U : Type u) (t : TopologicalSpace U),
      letI := t
      ∃ f : U → X, IsOpenEmbedding f ∧ x ∈ Set.range f ∧ topologicalKrullDim U ≤ d) :
    topologicalKrullDim X ≤ d := by
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨U, t, f, hf, ⟨y, rfl⟩, hd⟩ := h x
  letI := t
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding f hf
  let W := e.symm ⟨Z, ⟨y, hx⟩⟩
  have he : IrreducibleCloseds.map f hf.continuous W = Z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z, ⟨y, hx⟩⟩)
  rw [← he, hf.coheight_map]
  exact (Order.coheight_le_krullDim W).trans hd

end Q473.CountBridge
