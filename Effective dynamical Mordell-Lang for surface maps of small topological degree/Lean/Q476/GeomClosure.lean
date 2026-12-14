import Mathlib

/-!
# Exceptional projections and the closure of the legal return graph

All topologies below are topologies on geometric points. In particular the
ambient space of a graph can carry its own Zariski topology. No topological
product description of a product variety is required.
-/

namespace Q476.GeomClosure

variable {Z X : Type*} [TopologicalSpace Z]

/-- A proper closed subset of the graph cannot project onto the whole
surface when the first projection has singleton fibres on the legal graph. -/
theorem projection_proper
    {first : Z → X} {legalGraph zeros : Set Z}
    (single : ∀ z ∈ legalGraph, ∀ w ∈ closure legalGraph, first w = first z → w = z)
    (inside : zeros ⊆ closure legalGraph)
    (closed : IsClosed zeros) (proper : ¬ closure legalGraph ⊆ zeros) :
    ¬ Set.univ ⊆ first '' zeros := by
  intro full
  apply proper
  refine closure_minimal ?_ closed
  intro z hz
  obtain ⟨w, hw, same⟩ := full (Set.mem_univ (first z))
  exact (single z hz w (inside hw) same) ▸ hw

/-- A proper closed target can be added without losing properness. -/
theorem union_proper [TopologicalSpace X] {target projected : Set X}
    (irreducible : IsPreirreducible (Set.univ : Set X))
    (ht : IsClosed target) (hp : IsClosed projected)
    (pt : ¬ Set.univ ⊆ target) (pp : ¬ Set.univ ⊆ projected) :
    ¬ Set.univ ⊆ target ∪ projected := by
  intro full
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp irreducible
    target projected ht hp full).elim pt pp

/-- In an irredundant finite component decomposition, take `other` to be
the union of the remaining components. Restricting to the legal graph
before taking the closure forces the first projection of every curve
component to have infinite image. -/
theorem first_image_infinite [T1Space Z]
    {first : Z → X} {legalPairs curve other : Set Z}
    (injective : Set.InjOn first legalPairs)
    (decomposition : closure legalPairs = curve ∪ other)
    (irreducible : IsPreirreducible curve) (infinite : curve.Infinite)
    (rest : IsClosed other) (essential : ¬ curve ⊆ other) :
    (first '' curve).Infinite := by
  intro finiteImage
  have few : (legalPairs ∩ curve).Finite := by
    have finiteRestricted : (first '' (legalPairs ∩ curve)).Finite :=
      finiteImage.subset (Set.image_mono Set.inter_subset_right)
    exact finiteRestricted.of_finite_image (injective.mono Set.inter_subset_left)
  have cover : legalPairs ⊆ (legalPairs ∩ curve) ∪ other := by
    intro z hz
    have h : z ∈ curve ∪ other := decomposition ▸ (subset_closure hz : z ∈ closure legalPairs)
    exact h.imp_left fun hc => ⟨hz, hc⟩
  have included : curve ⊆ closure legalPairs := by
    rw [decomposition]
    exact Set.subset_union_left
  have bound := included.trans (closure_minimal cover (few.isClosed.union rest))
  have either := isPreirreducible_iff_isClosed_union_isClosed.mp irreducible
    (legalPairs ∩ curve) other few.isClosed rest bound
  exact infinite (few.subset (either.resolve_right essential))

end Q476.GeomClosure
