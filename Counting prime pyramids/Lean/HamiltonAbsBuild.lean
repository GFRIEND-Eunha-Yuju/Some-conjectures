import HamiltonAbsFlex
import HamiltonAbsCombine
namespace Q404
variable {α : Type} [DecidableEq α] {E : α → α → Prop}
theorem buildFlexible {K : Finset (α × α)} {d c : ℕ} (hc : Cover E K d) (hc2 : 2 ≤ c)
    (gad : ∀ p ∈ K, ∀ B : Finset α, B.card ≤ 3*c*(K.card+1) →
      ∃ t S, Flexible E {p} p.1 t S ∧ S.card ≤ c ∧ Disjoint (S \ {p.1,p.2}) B)
    (con : ∀ x y, x ≠ y → ∀ B : Finset α, B.card ≤ 3*c*(K.card+1) →
      ∃ U, Chain E x y U ∧ U.card ≤ c ∧ Disjoint (U \ {x,y}) B)
    (J : Finset (α × α)) (hj : J ⊆ K) (hjne : J.Nonempty) :
    ∃ x y S, Flexible E J x y S ∧ S.card ≤ 2*c*J.card ∧ Disjoint S (Ends (K \ J)) := by
  induction J using Finset.induction_on with
  | empty => simp at hjne
  | @insert p J hp ih =>
    have hpK := hj (Finset.mem_insert_self p J)
    have hJK : J ⊆ K := (Finset.subset_insert ..).trans hj
    have he : Disjoint ({p.1,p.2} : Finset α) (Ends (K \ insert p J)) := by
      rw [Finset.disjoint_left]
      intro z hz h
      obtain ⟨q,hq,hzq⟩ := Finset.mem_biUnion.mp h
      rw [Finset.mem_sdiff, Finset.mem_insert] at hq
      exact Finset.disjoint_left.mp (hc.disjoint p hpK q hq.1
        (fun e => hq.2 (.inl e.symm))) hz hzq
    have ssub : Ends (K \ insert p J) ⊆ Ends (K \ J) := by
      intro z hz
      obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hq).1, fun h' => (Finset.mem_sdiff.mp hq).2
          (Finset.mem_insert_of_mem h')⟩,h⟩
    have ecard := (ends_card K)
    have subK : Ends (K \ insert p J) ⊆ Ends K := by
      intro z hz
      obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨q,(Finset.mem_sdiff.mp hq).1,h⟩
    have ck := Nat.mul_le_mul_right K.card hc2
    rw [Finset.card_insert_of_notMem hp]
    by_cases hj' : J.Nonempty
    · obtain ⟨x,y,S,hs,hsc,hsd⟩ := ih hJK hj'
      have sc := hsc.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hJK))
      have ss : Disjoint S ({p.1,p.2} : Finset α) := hsd.mono_right (by
        intro z hz
        exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hpK,hp⟩,hz⟩)
      obtain ⟨t,T,ht,htc,htd⟩ := gad p hpK (S ∪ Ends K) (by
        apply (Finset.card_union_le ..).trans
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] 
        rw [Nat.mul_assoc] at sc
        omega)
      have ds : Disjoint S T := by
        simp only [Finset.disjoint_left,Finset.mem_sdiff,Finset.mem_union] at ss htd ⊢
        exact fun z hz hz' => htd ⟨hz',ss hz⟩ (.inl hz)
      have dt : Disjoint T (Ends (K \ insert p J)) := by
        simp only [Finset.disjoint_left,Finset.mem_sdiff,Finset.mem_union] at he htd ⊢
        exact fun z hz hz' => htd ⟨hz,fun h => he h hz'⟩ (.inr (subK hz'))
      have hne : y ≠ p.1 := fun e => Finset.disjoint_left.mp ds hs.1.right (e.symm ▸ ht.1.left)
      obtain ⟨U,hu,huc,hud⟩ := con y p.1 hne (S ∪ T ∪ Ends K) (by
        apply (Finset.card_union_le ..).trans
        have := Finset.card_union_le S T
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
        rw [Nat.mul_assoc] at sc
        omega)
      refine ⟨x,t,_,hs.combine ht hu hp ds (hud.mono_right (Finset.subset_union_left ..)),?_,?_⟩
      · have := Finset.card_union_le S T
        have := Finset.card_union_le (S ∪ T) U
        rw [Nat.mul_add,Nat.mul_one]
        omega
      · have dd := Finset.disjoint_union_left.mpr ⟨hsd.mono_right ssub,dt⟩
        refine Finset.disjoint_union_left.mpr ⟨dd, ?_⟩
        rw [Finset.disjoint_left]
        intro z hz hz'
        apply Finset.disjoint_left.mp hud _ (Finset.mem_union_right _ (subK hz'))
        refine Finset.mem_sdiff.mpr ⟨hz,fun h => Finset.disjoint_left.mp dd ?_ hz'⟩
        simp at h
        rcases h with rfl|rfl
        · exact Finset.mem_union_left _ hs.1.right
        · exact Finset.mem_union_right _ ht.1.left
    · rw [Finset.not_nonempty_iff_eq_empty] at hj'
      subst J
      obtain ⟨t,T,ht,htc,htd⟩ := gad p hpK (Ends K) (by
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
        omega)
      refine ⟨p.1,t,T,ht,by simp; omega,?_⟩
      simp only [Finset.disjoint_left,Finset.mem_sdiff] at he htd ⊢
      exact fun z hz hz' => htd ⟨hz,fun h => he h hz'⟩ (subK hz')
end Q404
