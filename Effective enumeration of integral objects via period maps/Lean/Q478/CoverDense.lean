import Mathlib.Topology.Homeomorph.Defs

namespace Q478.Cover

/-- Topological part of the common-open argument in the period proposition.
The source is already restricted to the isomorphism locus. The chosen chart
is an open of the cover lying in the selected component. Algebraicity of the
chart identification and the projection is separate geometric input. -/
theorem pullback_common_open
    {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    (projection : X → Y) (continuous_projection : Continuous projection)
    (onto : Function.Surjective projection)
    (arrow : X → X → Prop)
    (invariant : ∀ x y, arrow x y → projection x = projection y)
    (component chart : Set Y) (inside : chart ⊆ component)
    (chart_open : IsOpen chart) (inhabited_chart : chart.Nonempty)
    (target : Set M) (dense_target : Dense target) (identify : chart ≃ₜ target) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ projection ⁻¹' component ∧
      (∀ x y, arrow x y → (x ∈ U ↔ y ∈ U)) ∧
      ∃ f : U → M, Continuous f ∧ Set.range f = target ∧ DenseRange f ∧
        ∀ x y : U, arrow x.val y.val → f x = f y := by
  let U := projection ⁻¹' chart
  let lift : U → chart := fun x => ⟨projection x.val, x.property⟩
  have valU : Continuous (Subtype.val : U → X) := continuous_induced_dom
  have valTarget : Continuous (Subtype.val : target → M) := continuous_induced_dom
  have continuous_lift : Continuous lift :=
    continuous_induced_rng.2 (continuous_projection.comp valU)
  let f : U → M := fun x => (identify (lift x)).val
  have image_eq : Set.range f = target := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (identify (lift x)).property
    · intro hz
      obtain ⟨y, hy⟩ := identify.surjective ⟨z, hz⟩
      obtain ⟨x, hx⟩ := onto y.val
      have hu : x ∈ U := show projection x ∈ chart from hx.symm ▸ y.property
      have he : lift ⟨x, hu⟩ = y := Subtype.ext hx
      refine ⟨⟨x, hu⟩, ?_⟩
      change (identify (lift ⟨x, hu⟩)).val = z
      rw [he, hy]
  refine ⟨U, chart_open.preimage continuous_projection, ?_, ?_, ?_, f,
    valTarget.comp (identify.continuous.comp continuous_lift),
    image_eq, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := inhabited_chart
    obtain ⟨x, hx⟩ := onto y
    exact ⟨x, show projection x ∈ chart from hx.symm ▸ hy⟩
  · exact fun _ hx => inside hx
  · intro x y h
    change projection x ∈ chart ↔ projection y ∈ chart
    rw [invariant x y h]
  · change Dense (Set.range f)
    rw [image_eq]
    exact dense_target
  · intro x y h
    have he : lift x = lift y := Subtype.ext (invariant _ _ h)
    exact congrArg (fun z : chart => (identify z).val) he

end Q478.Cover
