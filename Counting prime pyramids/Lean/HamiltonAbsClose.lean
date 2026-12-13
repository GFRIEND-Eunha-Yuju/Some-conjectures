import HamiltonAbsDecomp
namespace Q404

theorem closeChain {α : Type} [Fintype α] [DecidableEq α] {E : α → α → Prop}
    {x y : α} {S T : Finset α} (h : Chain E x y S) (g : Chain E y x T)
    (hne : x ≠ y) (hd : Disjoint (T \ {x,y}) S) (hu : S ∪ T = Finset.univ) :
    ∃ ρ : Equiv.Perm α, (∀ i, E i (ρ i)) ∧ ∀ i j, ρ.SameCycle i j := by
  obtain ⟨l,hn,rfl,hy,hx,hc⟩ := g
  cases l with
  | nil => simp at hy
  | cons a l =>
    simp only [List.head?_cons,Option.some.injEq] at hy
    subst a
    induction l generalizing S y with
    | nil => simp_all
    | cons z l ih =>
      obtain ⟨hey,hc'⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨hyz,hn'⟩ := List.nodup_cons.mp hn
      have hx' : (z :: l).getLast? = some x := by simpa using hx
      have zy : z ≠ y := fun e => hyz (by simp [e])
      by_cases ex : x = z
      · subst z
        have empty : l = [] := by
          by_contra H
          have last : l.getLast? = some x := by cases l <;> simp_all
          exact (List.nodup_cons.mp hn').1 (List.mem_of_getLast? last)
        subst l
        have hS : S = Finset.univ := by
          rw [← hu,Finset.left_eq_union]
          intro i hi
          simp at hi
          rcases hi with rfl | rfl
          · exact h.right
          · exact h.left
        exact chain_hamilton (hS ▸ h : Chain E x y Finset.univ) hey
      have zs : z ∉ S := Finset.disjoint_left.mp hd (by simp [zy,Ne.symm ex])
      have hg : Chain E z z {z} := ⟨[z],by simp⟩
      have hs := h.append hg (by simpa using zs) hey
      refine ih hs ex hn' ?_ ?_ hx' hc'
      · rw [Finset.disjoint_left]
        intro i hi hi'
        obtain ⟨hm,hnm⟩ := Finset.mem_sdiff.mp hi
        have iy : i ≠ y := by
          intro e
          subst i
          exact hyz (List.mem_toFinset.mp hm)
        rcases Finset.mem_union.mp hi' with hiS | hiz
        · exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr
            ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem y (List.mem_toFinset.mp hm)),
             by simp_all only [Finset.mem_insert,Finset.mem_singleton,not_or]; tauto⟩) hiS
        · exact hnm (Finset.mem_insert_of_mem (Finset.mem_singleton.mp hiz ▸ Finset.mem_singleton_self _))
      · rw [← hu]
        have hyS := h.right
        ext i
        simp only [Finset.mem_union,List.mem_toFinset,List.mem_cons,Finset.mem_singleton]
        grind
end Q404

