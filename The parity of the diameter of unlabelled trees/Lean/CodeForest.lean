import TreeBase
namespace Walsh.Code
open Finset
open scoped Classical
noncomputable def forest {α : Type} (A : ℕ → Finset α) : ℕ → Finset (Multiset α)
  | 0 => {0}
  | n+1 => (range (n+1)).attach.biUnion fun i =>
    (A (n+1-i.val) ×ˢ forest A i.val).image (fun p => p.1 ::ₘ p.2)
termination_by n => n
decreasing_by exact mem_range.mp i.property

theorem mem_forest {α : Type} (w : α → ℕ) (A : ℕ → Finset α) (P : α → Prop)
    (pos : ∀ a, 0 < w a) (ha : ∀ n a, a ∈ A n ↔ w a = n ∧ P a)
    (n : ℕ) (s : Multiset α) :
    s ∈ forest A n ↔ (s.map w).sum = n ∧ ∀ a ∈ s, P a := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero =>
      rw [forest]
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s _ =>
        simp only [mem_singleton, Multiset.cons_ne_zero, Multiset.map_cons, Multiset.sum_cons]
        have := pos a
        exact iff_of_false id (fun h => by omega)
    | succ n =>
      rw [forest]
      constructor
      · intro h
        obtain ⟨i, _, h⟩ := mem_biUnion.mp h
        obtain ⟨⟨a,t⟩, hat, rfl⟩ := mem_image.mp h
        obtain ⟨ha', ht⟩ := mem_product.mp hat
        obtain ⟨hw,hp⟩ := (ha _ _).mp ha'
        have hi := mem_range.mp i.property
        obtain ⟨hs,hq⟩ := (ih _ hi t).mp ht
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons]
        exact ⟨by rw [hw,hs]; omega, fun b hb => hb.elim (fun e => e.symm ▸ hp) (hq b)⟩
      · intro h
        induction s using Multiset.induction_on with
        | empty => simp at h
        | cons a t _ =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons] at h
          have := pos a
          have hi : (t.map w).sum < n+1 := by omega
          refine mem_biUnion.mpr ⟨⟨_,mem_range.mpr hi⟩, mem_attach _ _, ?_⟩
          refine mem_image.mpr ⟨(a,t), mem_product.mpr ⟨?_,?_⟩,rfl⟩
          · apply (ha _ _).mpr
            exact ⟨by dsimp; omega, h.2 a (Or.inl rfl)⟩
          · exact (ih _ hi t).mpr ⟨rfl,fun b hb => h.2 b (Or.inr hb)⟩
end Walsh.Code
