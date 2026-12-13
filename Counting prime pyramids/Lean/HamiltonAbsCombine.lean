import HamiltonAbsFlex
import HamiltonAbsGlue
namespace Q404
theorem Chain.combine {α : Type} [DecidableEq α] {E : α → α → Prop} {x y a b : α}
    {S T U : Finset α} (h : Chain E x y S) (g : Chain E a b T) (c : Chain E y a U)
    (hd : Disjoint S T) (hc : Disjoint (U \ {y,a}) (S ∪ T)) :
    Chain E x b (S ∪ T ∪ U) := by
  have hs := h.right
  have ht := g.left
  rw [Finset.disjoint_left] at hd hc
  have hsu : Disjoint (S \ {y}) U := by
    rw [Finset.disjoint_left]
    intro i hi hu
    obtain ⟨si,ne⟩ := Finset.mem_sdiff.mp hi
    have ia : i ≠ a := by
      rintro rfl
      exact hd si ht
    exact hc (Finset.mem_sdiff.mpr ⟨hu, by simpa [ia] using ne⟩)
      (Finset.mem_union_left _ si)
  have hut : Disjoint ((S ∪ U) \ {a}) T := by
    rw [Finset.disjoint_left]
    intro i hi ti
    obtain ⟨su,ne⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_union.mp su with si | ui
    · exact hd si ti
    have iy : i ≠ y := by
      rintro rfl
      exact hd hs ti
    exact hc (Finset.mem_sdiff.mpr ⟨ui, by simpa [iy] using ne⟩)
      (Finset.mem_union_right _ ti)
  simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using
    (h.glue c hsu).glue g hut
theorem Flexible.combine {α : Type} [DecidableEq α] {E : α → α → Prop} {x y a b : α}
    {S T U : Finset α} {K : Finset (α × α)} {p : α × α}
    (h : Flexible E K x y S) (g : Flexible E {p} a b T) (c : Chain E y a U)
    (hp : p ∉ K) (hd : Disjoint S T) (hc : Disjoint (U \ {y,a}) (S ∪ T)) :
    Flexible E (insert p K) x b (S ∪ T ∪ U) := by
  refine ⟨h.1.combine g.1 c hd hc, ?_, ?_⟩
  · intro eq
    exact Finset.disjoint_left.mp hd h.1.left (eq.symm ▸ g.1.right)
  intro F hf hh hg
  have iK : K ⊆ insert p K := Finset.subset_insert _ _
  have iP : ({p} : Finset (α × α)) ⊆ insert p K := by simp
  have hiu : (insert p K).biUnion F = F p ∪ K.biUnion F := by ext; simp
  have hf' := hf
  rw [hiu] at hf'
  simp only [Finset.disjoint_union_left, Finset.disjoint_union_right] at hf'
  obtain ⟨⟨⟨sp,tp⟩,up⟩,⟨sk,tk⟩,uk⟩ := hf'
  have lh := h.2.2 F sk (fun i hi j hj => hh i (iK hi) j (iK hj))
    (fun i hi => hg i (iK hi))
  have rh := g.2.2 F (by simpa using tp) (fun i hi j hj => hh i (iP hi) j (iP hj))
    (fun i hi => hg i (iP hi))
  rw [Finset.singleton_biUnion] at rh
  have kp : Disjoint (K.biUnion F) (F p) := by
    rw [Finset.disjoint_left]
    intro z hz hzp
    obtain ⟨q,hq,hzq⟩ := Finset.mem_biUnion.mp hz
    exact Finset.disjoint_left.mp (hh q (iK hq) p (by simp)
      (by rintro rfl; contradiction)) hzq hzp
  have hdis : Disjoint (S ∪ K.biUnion F) (T ∪ F p) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨hd,tk.symm⟩,sp,kp⟩
  have havoid : Disjoint (U \ {y,a}) (S ∪ K.biUnion F ∪ (T ∪ F p)) := by
    have sub : U \ {y,a} ⊆ U := Finset.sdiff_subset
    simp only [Finset.disjoint_union_right] at hc ⊢
    exact ⟨⟨hc.1,uk.mono_left sub⟩,hc.2,up.mono_left sub⟩
  rw [hiu]
  simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using
    lh.combine rh c hdis havoid
end Q404



