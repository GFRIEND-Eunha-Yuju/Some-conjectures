import Mathlib

namespace Q473.Limit

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X]

/-- Compactness of the source makes the condition that a given point lies in
the image closed in the parameter. -/
theorem isClosed_mem_eval_range [CompactSpace X] [T1Space X]
    (ev : F → X → X) (hev : Continuous (Function.uncurry ev)) (y : X) :
    IsClosed {f : F | y ∈ Set.range (ev f)} := by
  have hproj : {f : F | y ∈ Set.range (ev f)} =
      Prod.fst '' (Function.uncurry ev ⁻¹' {y}) := by
    ext f
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(f, x), hx, rfl⟩
    · rintro ⟨⟨g, x⟩, hx, hgf⟩
      change g = f at hgf
      subst g
      exact ⟨x, hx⟩
  rw [hproj]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_singleton.preimage hev)

/-- A uniform lower image bound survives passage to a decreasing intersection
of closed upper bounds. In the lattice application, the lower bound comes from
multiplication by a fixed power of the prime. -/
theorem exists_lattice_sandwich [CompactSpace F] [CompactSpace X] [T1Space X]
    (ev : F → X → X) (hev : Continuous (Function.uncurry ev))
    (Λ : ℕ → Set X) (hclosed : ∀ k, IsClosed (Λ k)) (hanti : Antitone Λ)
    (W : Set X) (hW : (⋂ k, Λ k) = W) (c : X → X)
    (h : ∀ k, ∃ f, c '' W ⊆ Set.range (ev f) ∧ Set.range (ev f) ⊆ Λ k) :
    ∃ f, c '' W ⊆ Set.range (ev f) ∧ Set.range (ev f) ⊆ W := by
  have hlower : IsClosed {f : F | c '' W ⊆ Set.range (ev f)} := by
    have heq : {f : F | c '' W ⊆ Set.range (ev f)} =
        ⋂ y : ↥(c '' W), {f : F | y.val ∈ Set.range (ev f)} := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun hf y => hf y.property, fun hf y hy => hf ⟨y, hy⟩⟩
    rw [heq]
    exact isClosed_iInter fun y => isClosed_mem_eval_range ev hev y.val
  have hupper (k : ℕ) : IsClosed {f : F | Set.range (ev f) ⊆ Λ k} := by
    have heq : {f : F | Set.range (ev f) ⊆ Λ k} =
        ⋂ x : X, (fun f : F => ev f x) ⁻¹' Λ k := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
      constructor
      · exact fun hf x => hf ⟨x, rfl⟩
      · rintro hf _ ⟨x, rfl⟩
        exact hf x
    rw [heq]
    refine isClosed_iInter fun x => (hclosed k).preimage ?_
    exact hev.comp (continuous_id.prodMk (continuous_const (y := x)))
  let S (k : ℕ) := {f : F | c '' W ⊆ Set.range (ev f) ∧ Set.range (ev f) ⊆ Λ k}
  have hS (k : ℕ) : IsClosed (S k) := hlower.inter (hupper k)
  have hstep (k : ℕ) : S (k + 1) ⊆ S k := fun _ hf =>
    ⟨hf.1, hf.2.trans (hanti (Nat.le_succ k))⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hstep h (hS 0).isCompact hS
  have hall : ∀ k, f ∈ S k := Set.mem_iInter.mp hf
  refine ⟨f, (hall 0).1, ?_⟩
  rw [← hW]
  exact Set.subset_iInter fun k => (hall k).2

/-- The lattice bounds need only hold from a fixed level onwards. -/
theorem exists_lattice_sandwich_of_tail [CompactSpace F] [CompactSpace X] [T1Space X]
    (ev : F → X → X) (hev : Continuous (Function.uncurry ev))
    (Λ : ℕ → Set X) (hclosed : ∀ k, IsClosed (Λ k)) (hanti : Antitone Λ)
    (W : Set X) (hW : (⋂ k, Λ k) = W) (c : X → X) (a : ℕ)
    (h : ∀ k, a ≤ k → ∃ f, c '' Λ k ⊆ Set.range (ev f) ∧ Set.range (ev f) ⊆ Λ k) :
    ∃ f, c '' W ⊆ Set.range (ev f) ∧ Set.range (ev f) ⊆ W := by
  apply exists_lattice_sandwich ev hev Λ hclosed hanti W hW c
  intro k
  obtain ⟨f, hl, hu⟩ := h (max k a) (le_max_right k a)
  have hsub : W ⊆ Λ (max k a) := by
    rw [← hW]
    exact Set.iInter_subset Λ (max k a)
  exact ⟨f, (Set.image_mono hsub).trans hl, hu.trans (hanti (le_max_left k a))⟩

end Q473.Limit
