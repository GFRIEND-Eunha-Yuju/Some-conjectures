import PositivePeriodConnected

namespace Positive

theorem period_chain {I X R : Type} [TopologicalSpace X] {U : I → Set X}
    {s t : R → X} (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsConnected (U i))
    (hU : ∀ x, ∃ i, x ∈ U i) (e : X → R) (es : ∀ x, s (e x) = x)
    (et : ∀ x, t (e x) = x)
    (hsat : ∀ V : Set X, IsClopen V → (∀ r, s r ∈ V ↔ t r ∈ V) →
      V.Nonempty → V = Set.univ) (i₀ : I) :
    ∀ i, Relation.EqvGen (fun a b => ∃ r, s r ∈ U a ∧ t r ∈ U b) i₀ i := by
  let edge : I → I → Prop := fun a b => ∃ r, s r ∈ U a ∧ t r ∈ U b
  let V : Set X := {x | ∃ i, Relation.EqvGen edge i₀ i ∧ x ∈ U i}
  have mem : ∀ i x, x ∈ U i → (x ∈ V ↔ Relation.EqvGen edge i₀ i) := by
    intro i x hx
    constructor
    · rintro ⟨j, hj, hxj⟩
      exact Relation.EqvGen.trans _ j _ hj (Relation.EqvGen.rel _ _
        ⟨e x, (es x).symm ▸ hxj, (et x).symm ▸ hx⟩)
    · exact fun hi => ⟨i, hi, hx⟩
  have op : IsOpen V := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨i, hi, hx⟩
    exact ⟨U i, fun y hy => (mem i y hy).mpr hi, ho i, hx⟩
  have cl : IsClosed V := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    exact ⟨U i, fun y hy h => hx ((mem i x hi).mpr ((mem i y hy).mp h)), ho i, hi⟩
  have sat : ∀ r, s r ∈ V ↔ t r ∈ V := by
    intro r
    obtain ⟨i, hi⟩ := hU (s r)
    obtain ⟨j, hj⟩ := hU (t r)
    have hij : Relation.EqvGen edge i j := Relation.EqvGen.rel _ _ ⟨r, hi, hj⟩
    rw [mem i _ hi, mem j _ hj]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ h hij,
      fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hij)⟩
  obtain ⟨x, hx⟩ := (hc i₀).nonempty
  have hall := hsat V (by constructor <;> assumption) sat ⟨x, i₀, Relation.EqvGen.refl _, hx⟩
  intro i
  obtain ⟨y, hy⟩ := (hc i).nonempty
  exact (mem i y hy).mp (by rw [hall]; exact Set.mem_univ _)

end Positive

#print axioms Positive.period_chain
