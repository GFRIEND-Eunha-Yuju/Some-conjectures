import HamiltonAbsBase
namespace Q404
variable {α : Type} [DecidableEq α] {E : α → α → Prop} {x y b : α} {S T : Finset α}
theorem Chain.glue (h : Chain E x y S) (g : Chain E y b T) (hd : Disjoint (S \ {y}) T) :
    Chain E x b (S ∪ T) := by
  obtain ⟨l,hl,rfl,ha,hb,cl⟩ := g
  cases l with
  | nil => simp at ha
  | cons a t =>
    simp at ha
    subst a
    cases t with
    | nil =>
      simp at hb
      subst b
      simpa [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr h.right)] using h
    | cons a t =>
      have hn := List.nodup_cons.mp hl
      have ht : Disjoint S (a :: t).toFinset := by
        rw [Finset.disjoint_left]
        intro z hz htz
        have hzy : z ≠ y := by
          rintro rfl
          exact hn.1 (List.mem_toFinset.mp htz)
        exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨hz,by simp [hzy]⟩) (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp htz)))
      obtain ⟨he,hc⟩ := List.isChain_cons_cons.mp cl
      have hr : Chain E a b (a :: t).toFinset :=
        ⟨_,hn.2,rfl,rfl,by simpa using hb,hc⟩
      have eq : S ∪ (y :: a :: t).toFinset = S ∪ (a :: t).toFinset := by
        ext z
        have := h.right
        simp
        grind
      rw [eq]
      exact h.append hr ht he
end Q404

