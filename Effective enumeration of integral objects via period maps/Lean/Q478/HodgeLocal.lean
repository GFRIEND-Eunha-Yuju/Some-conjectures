import Mathlib.Topology.Separation.Hausdorff

namespace Q478.Hodge

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Each point is isolated in its fibre. -/
def isolatedFibres (f : X → D) : Prop :=
  ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, f z = f x → z = x

/-- Discreteness of the lift fibres survives pullback along a continuous
normalization map with finite fibres. -/
theorem isolatedFibres.pullback [T1Space X] {f : Y → D} (hf : isolatedFibres f)
    {p : X → Y} (hp : Continuous p) (hfin : ∀ y, Set.Finite {x | p x = y}) :
    isolatedFibres (fun x => f (p x)) := by
  intro x
  obtain ⟨U, ho, hx, hu⟩ := hf (p x)
  refine ⟨(p ⁻¹' U) ∩ ({z | p z = p x} \ {x})ᶜ,
    (ho.preimage hp).inter (hfin (p x)).sdiff.isClosed.isOpen_compl,
    ⟨hx, fun h => h.2 rfl⟩, ?_⟩
  intro z hz he
  by_contra hne
  exact hz.2 ⟨hu (p z) hz.1 he, hne⟩

omit [TopologicalSpace Y] in
/-- The horizontal condition on a test chart follows from closedness and
surjectivity of the differential above a dense set. -/
theorem horizontal_on_test {A B : Type*} (p : Y → X) (dp : Y → B → A)
    (horizontal : X → A → Prop)
    (closed : IsClosed {x | ∀ v, horizontal x v})
    (dense : Dense {x | ∃ y, p y = x ∧ Function.Surjective (dp y)})
    (upstairs : ∀ y w, horizontal (p y) (dp y w)) :
    ∀ x v, horizontal x v := by
  have h : {x | ∃ y, p y = x ∧ Function.Surjective (dp y)} ⊆
      {x | ∀ v, horizontal x v} := by
    rintro _ ⟨y, rfl, hs⟩ v
    obtain ⟨w, rfl⟩ := hs v
    exact upstairs y w
  intro x
  exact closure_minimal h closed (dense x)

end Q478.Hodge
