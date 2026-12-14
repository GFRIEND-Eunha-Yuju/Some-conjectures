import Mathlib

/-!
The local step of the orbit matching argument. The caller supplies separation
within each side of a zero block. Keeping indices as tags preserves equal
values carried by different summands.
-/

namespace Q472.Pairing.Colors

variable {I J V : Type*} [AddCommGroup V]

/-- A nonempty zero block with nonzero terms and at most one index of each
colour contains precisely one index of each colour. -/
theorem block_pair_mem (f : I ⊕ J → V) (b : Finset (I ⊕ J))
    (hb : b.Nonempty) (hz : (∑ z ∈ b, f z) = 0)
    (hn : ∀ z ∈ b, f z ≠ 0)
    (hl : ∀ i k : I, Sum.inl i ∈ b → Sum.inl k ∈ b → i = k)
    (hr : ∀ j k : J, Sum.inr j ∈ b → Sum.inr k ∈ b → j = k) :
    ∃ i j, Sum.inl i ∈ b ∧ Sum.inr j ∈ b ∧
      (∀ z ∈ b, z = Sum.inl i ∨ z = Sum.inr j) ∧ f (.inl i) + f (.inr j) = 0 := by
  classical
  obtain ⟨x, hx⟩ := hb
  have hsecond : ∃ y ∈ b, y ≠ x := by
    by_contra h
    have hsingle : b = {x} := by
      ext y
      rw [Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hne
        exact h ⟨y, hy, hne⟩
      · rintro rfl
        exact hx
    apply hn x hx
    simpa only [hsingle, Finset.sum_singleton] using hz
  obtain ⟨y, hy, hne⟩ := hsecond
  have hboth : ∃ i j, Sum.inl i ∈ b ∧ Sum.inr j ∈ b := by
    cases x with
    | inl i =>
      cases y with
      | inl k => exact (hne (congrArg Sum.inl (hl k i hy hx))).elim
      | inr j => exact ⟨i, j, hx, hy⟩
    | inr j =>
      cases y with
      | inl i => exact ⟨i, j, hy, hx⟩
      | inr k => exact (hne (congrArg Sum.inr (hr k j hy hx))).elim
  obtain ⟨i, j, hi, hj⟩ := hboth
  have hcover : ∀ z ∈ b, z = Sum.inl i ∨ z = Sum.inr j := by
    intro z h
    cases z with
    | inl k => exact Or.inl (congrArg Sum.inl (hl k i h hi))
    | inr k => exact Or.inr (congrArg Sum.inr (hr k j h hj))
  refine ⟨i, j, hi, hj, hcover, ?_⟩
  have hpair : b = {Sum.inl i, Sum.inr j} := by
    ext z
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hcover z, ?_⟩
    rintro (rfl | rfl)
    · exact hi
    · exact hj
  have hdisjoint : (Sum.inl i : I ⊕ J) ∉ ({Sum.inr j} : Finset (I ⊕ J)) := by
    simp
  rw [hpair, Finset.sum_insert hdisjoint, Finset.sum_singleton] at hz
  exact hz

/-- Coverage and cancellation for the two summands in the block. -/
theorem block_pair (f : I ⊕ J → V) (b : Finset (I ⊕ J))
    (hb : b.Nonempty) (hz : (∑ z ∈ b, f z) = 0)
    (hn : ∀ z ∈ b, f z ≠ 0)
    (hl : ∀ i k : I, Sum.inl i ∈ b → Sum.inl k ∈ b → i = k)
    (hr : ∀ j k : J, Sum.inr j ∈ b → Sum.inr k ∈ b → j = k) :
    ∃ i j, (∀ z ∈ b, z = Sum.inl i ∨ z = Sum.inr j) ∧ f (.inl i) + f (.inr j) = 0 := by
  obtain ⟨i, j, _, _, hcover, hsum⟩ := block_pair_mem f b hb hz hn hl hr
  exact ⟨i, j, hcover, hsum⟩

end Q472.Pairing.Colors
