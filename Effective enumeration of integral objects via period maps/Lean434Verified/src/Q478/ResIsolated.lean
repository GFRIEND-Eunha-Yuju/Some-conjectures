import Mathlib.Topology.Irreducible

namespace Q478.Res

open Set

variable {X : Type*}

/-- An infinite component meets the complement of any finite exceptional set. -/
theorem component_meets_compl_finite {component exceptional : Set X}
    (hinf : component.Infinite) (hfin : exceptional.Finite) :
    (component ∩ exceptionalᶜ).Nonempty := by
  by_contra hempty
  apply hinf
  apply hfin.subset
  intro x hx
  by_contra hex
  exact hempty ⟨x, hx, hex⟩

variable [TopologicalSpace X]

/-- Topological step in resolutions.tex, lines 67–75. The geometric inputs
are infinitude and irreducibility of the component, finiteness and closedness
of the ambient singular locus, and a smooth point of the node on this component. -/
theorem isolated_smooth_intersection {component smooth singular : Set X}
    (hirr : IsPreirreducible component) (hinf : component.Infinite)
    (hopen : IsOpen smooth) (hmeets : (component ∩ smooth).Nonempty)
    (hclosed : IsClosed singular) (hfin : singular.Finite) :
    IsOpen (smooth ∩ singularᶜ) ∧
      component ⊆ closure (component ∩ (smooth ∩ singularᶜ)) := by
  have hop := hopen.inter hclosed.isOpen_compl
  have hnon := hirr smooth singularᶜ hopen hclosed.isOpen_compl hmeets
    (component_meets_compl_finite hinf hfin)
  refine ⟨hop, ?_⟩
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨y, hy, hyU, hyg⟩ :=
    hirr U (smooth ∩ singularᶜ) hU hop ⟨x, hx, hxU⟩ hnon
  exact ⟨y, hyU, hy, hyg⟩

end Q478.Res
