import Mathlib.Topology.Maps.Basic

/-! Underlying closed sets of strict transforms in resolutions.tex.
The scheme-theoretic identification of reduced structures is separate. -/

open Set

namespace Q478.Res

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pulling a closed support back along a continuous open map. -/
theorem pullback_closure {f : X → Y} (hc : Continuous f) (ho : IsOpenMap f)
    (s : Set Y) : f ⁻¹' closure s = closure (f ⁻¹' s) := by
  apply Subset.antisymm
  · intro x hx
    by_contra h
    have hsub : s ⊆ (f '' (closure (f ⁻¹' s))ᶜ)ᶜ := by
      intro y hy
      rintro ⟨z, hz, rfl⟩
      exact hz (subset_closure (show z ∈ f ⁻¹' s from hy))
    have hcl := closure_minimal hsub (ho _ isClosed_closure.isOpen_compl).isClosed_compl
    exact hcl (show f x ∈ closure s from hx) ⟨x, h, rfl⟩
  · exact closure_minimal (fun _ hx => subset_closure hx) (isClosed_closure.preimage hc)

/-- The two arrow projections preserve the same closed support. -/
theorem arrow_closure {p q : X → Y} (hp : Continuous p) (hq : Continuous q)
    (hop : IsOpenMap p) (hoq : IsOpenMap q) {s : Set Y}
    (hs : p ⁻¹' s = q ⁻¹' s) :
    p ⁻¹' closure s = q ⁻¹' closure s := by
  rw [pullback_closure hp hop, pullback_closure hq hoq, hs]

/-- A closed continuous projection takes the closure of the lifted open
onto the closure of its image. -/
theorem projection_closure {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (s : Set X) : f '' closure s = closure (f '' s) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hsub : s ⊆ f ⁻¹' closure (f '' s) :=
      fun z hz => subset_closure (show f z ∈ f '' s from ⟨z, hz, rfl⟩)
    exact closure_minimal hsub (isClosed_closure.preimage hc) hx
  · exact closure_minimal (image_mono subset_closure) (hf _ isClosed_closure)

end Q478.Res
