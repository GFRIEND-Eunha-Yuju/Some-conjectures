import HamiltonAbsBase

namespace Q404
open Equiv Equiv.Perm
variable {α : Type} [Fintype α] [DecidableEq α] {E : α → α → Prop}

theorem chain_hamilton {x y : α} (hc : Chain E x y Finset.univ) (he : E y x) :
    ∃ ρ : Equiv.Perm α, (∀ i, E i (ρ i)) ∧ ∀ i j, ρ.SameCycle i j := by
  obtain ⟨l,hn,hu,hx,hy,hl⟩ := hc
  cases l with
  | nil => simp at hx
  | cons a l =>
    simp only [List.head?_cons,Option.some.injEq] at hx
    subst a
    have hm (i : α) : i ∈ x :: l := List.mem_toFinset.mp (hu ▸ Finset.mem_univ i : i ∈ (x :: l).toFinset)
    have hs (i : α) : (x :: l).formPerm.SameCycle x i := by
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp (hm i)
      exact ⟨(k : ℤ), by rw [zpow_natCast,List.formPerm_pow_apply_head x l hn]; simp only [Nat.mod_eq_of_lt hk]⟩
    refine ⟨_,?_,fun i j => (hs i).symm.trans (hs j)⟩
    intro i
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp (hm i)
    by_cases h : k+1 < (x :: l).length
    · rw [List.formPerm_apply_lt_getElem _ hn k h]
      exact List.isChain_iff_getElem.mp hl k h
    · have eq : (x :: l)[k] = (x :: l).getLast (by simp) := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      rw [eq,List.formPerm_apply_getLast]
      rw [List.getLast?_eq_some_getLast (by simp), Option.some.injEq] at hy
      rwa [hy]

private theorem reps {β : Type} [Fintype β] (σ : Perm β) :
    ∃ T : Finset β, (∀ i ∈ T, ∀ j ∈ T, σ.SameCycle i j → i=j) ∧
      ∀ i, ∃ j ∈ T, σ.SameCycle j i := by
  classical
  let R : Setoid β := ⟨σ.SameCycle, SameCycle.equivalence σ⟩
  let f : β → β := fun i => (Quotient.mk R i).out
  have hf (i : β) : σ.SameCycle (f i) i := Quotient.exact (Quotient.out_eq (Quotient.mk R i))
  refine ⟨Finset.univ.image f, ?_, fun i => ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_univ _),hf i⟩⟩
  intro i hi j hj h
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg Quotient.out (show Quotient.mk R a = Quotient.mk R b from
    Quotient.sound ((hf a).symm.trans (h.trans (hf b))))

theorem decompose_cycles {S : Finset α} {d : ℕ}
    (σ : Equiv.Perm {i // i ∉ S}) (hσ : ∀ i : {i // i ∉ S}, E i (σ i))
    (hd : ∀ T : Finset {i // i ∉ S}, (∀ i ∈ T, ∀ j ∈ T, σ.SameCycle i j → i=j) → T.card ≤ d) :
    ∃ P : Finset (α × α × Finset α), P.card ≤ d ∧
      (∀ p ∈ P, Chain E p.1 p.2.1 p.2.2) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p.2.2 q.2.2) ∧ P.biUnion (fun p => p.2.2) = Sᶜ := by
  classical
  let β := {i // i ∉ S}
  have hp (i : β) : ∃ p : α × α × Finset α, Chain E p.1 p.2.1 p.2.2 ∧
      ∀ x, x ∈ p.2.2 ↔ ∃ j : β, σ.SameCycle i j ∧ j.val = x := by
    have hlist : ∃ l : List β, l.Nodup ∧ l.IsChain (fun x y => E x.val y.val) ∧
        ∀ j, j ∈ l ↔ σ.SameCycle i j := by
      by_cases h : i ∈ σ.support
      · refine ⟨σ.toList i,nodup_toList _ _,?_,fun j => by simp [mem_toList_iff,h]⟩
        rw [List.isChain_iff_getElem]
        intro k hk
        simp only [getElem_toList,pow_succ',Perm.mul_apply]
        apply hσ
      · refine ⟨[i],by simp,by simp,fun j => ?_⟩
        rw [List.mem_singleton]
        exact ⟨fun e => e ▸ SameCycle.refl σ i, fun h' => (h'.eq_of_left
          (by simpa [Function.IsFixedPt] using h)).symm⟩
    obtain ⟨l,hn,hc,hm⟩ := hlist
    have ne : l.map Subtype.val ≠ [] := by
      have hi := (hm i).mpr (SameCycle.refl σ i)
      exact List.ne_nil_of_mem (List.mem_map_of_mem (f := Subtype.val) hi)
    refine ⟨((l.map Subtype.val).head ne,(l.map Subtype.val).getLast ne,(l.map Subtype.val).toFinset),
      ⟨_,hn.map Subtype.val_injective,rfl,List.head?_eq_some_head ne,List.getLast?_eq_some_getLast ne,?_⟩,?_⟩
    · simpa only [List.isChain_map] using hc
    · intro x
      simp only [List.mem_toFinset,List.mem_map,hm] <;> rfl
  choose f hf he using hp
  obtain ⟨T,ht,hu⟩ := reps σ
  refine ⟨T.image f, Finset.card_image_le.trans (hd T ht),?_,?_,?_⟩
  · simpa only [Finset.forall_mem_image] using (fun i (_ : i ∈ T) => hf i)
  · simp only [Finset.forall_mem_image]
    intro i hi j hj h
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := (he i x).mp hx
    obtain ⟨b,hb,hba⟩ := (he j _).mp hy
    have : b = a := Subtype.ext hba
    subst b
    exact h (congrArg f (ht i hi j hj (ha.trans hb.symm)))
  · ext x
    rw [Finset.mem_biUnion, Finset.mem_compl]
    constructor
    · rintro ⟨p,hp',hx⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨j,_,rfl⟩ := (he i x).mp hx
      exact j.property
    · intro hx
      obtain ⟨j,hj,h⟩ := hu ⟨x,hx⟩
      exact ⟨f j,Finset.mem_image_of_mem _ hj,(he j x).mpr ⟨⟨x,hx⟩,h,rfl⟩⟩
end Q404

