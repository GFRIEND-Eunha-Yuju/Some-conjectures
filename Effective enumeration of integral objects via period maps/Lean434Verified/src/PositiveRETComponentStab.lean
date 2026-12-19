import Mathlib

namespace Positive

theorem ret_component_stab {G E X : Type} [Group G] [TopologicalSpace E]
    (f : E → X) (x : E) (a : G → E → E) (hc : ∀ g, Continuous (a g))
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g h x, a (g * h) x = a g (a h x))
    (hover : ∀ g x, f (a g x) = f x) (hfree : ∀ x g, a g x = x → g = 1)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ (H : Subgroup G) (b : H → connectedComponent x → connectedComponent x),
      (∀ g, g ∈ H ↔ a g x ∈ connectedComponent x) ∧
      (∀ g z, (b g z).val = a g.val z.val) ∧ (∀ g, Continuous (b g)) ∧
      (∀ z, b 1 z = z) ∧ (∀ g h z, b (g * h) z = b g (b h z)) ∧
      (∀ g z, f (b g z).val = f z.val) ∧ (∀ z g, b g z = z → g = 1) ∧
      ∀ z w : connectedComponent x, f z.val = f w.val → ∃ g, b g z = w := by
  have stable (g : G) {y : E} (hy : y ∈ connectedComponent x)
      (hg : a g y ∈ connectedComponent x) :
      Set.MapsTo (a g) (connectedComponent x) (connectedComponent x) := by
    intro z hz
    rw [connectedComponent_eq hy] at hz
    rw [connectedComponent_eq hg]
    exact (hc g).mapsTo_connectedComponent y hz
  let H : Subgroup G :=
    { carrier := {g | a g x ∈ connectedComponent x}
      one_mem' := by
        change a 1 x ∈ connectedComponent x
        rw [h1]
        exact mem_connectedComponent
      mul_mem' := by
        intro g h hg hh
        change a (g * h) x ∈ connectedComponent x
        rw [hm]
        exact stable g mem_connectedComponent hg hh
      inv_mem' := by
        intro g hg
        have hi : a g⁻¹ (a g x) ∈ connectedComponent x := by
          rw [← hm, inv_mul_cancel, h1]
          exact mem_connectedComponent
        exact stable g⁻¹ hg hi mem_connectedComponent }
  let b : H → connectedComponent x → connectedComponent x :=
    fun g z => ⟨a g.val z.val, stable g.val mem_connectedComponent g.property z.property⟩
  refine ⟨H, b, fun _ => Iff.rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    exact ((hc g.val).comp continuous_subtype_val).subtype_mk _
  · exact fun z => Subtype.ext (h1 z.val)
  · exact fun g h z => Subtype.ext (hm g.val h.val z.val)
  · exact fun g z => hover g.val z.val
  · intro z g e
    exact Subtype.ext (hfree z.val g.val (congrArg Subtype.val e))
  · intro z w e
    obtain ⟨g, hg⟩ := htrans z.val w.val e
    have hw : a g z.val ∈ connectedComponent x := hg.symm ▸ w.property
    exact ⟨⟨g, stable g z.property hw mem_connectedComponent⟩, Subtype.ext hg⟩

end Positive
