import Mathlib

namespace Walsh.Rose
open scoped Classical
noncomputable section
variable {α : Type}

def Occ (s : Multiset α) := Σ x : α, Fin (s.count x)

variable {s t : Multiset α}

def Occ.item (i : Occ s) : α := i.1

theorem Occ.item_mem (i : Occ s) : i.item ∈ s :=
  Multiset.count_pos.mp (lt_of_le_of_lt (Nat.zero_le _) i.2.isLt)

instance (s : Multiset α) : Finite (Occ s) := by
  let f : Occ s → (s.toFinset × Fin s.card) := fun i =>
    (⟨i.item, by simpa using i.item_mem⟩,
      ⟨i.2.val, i.2.isLt.trans_le (Multiset.count_le_card _ _)⟩)
  apply Finite.of_injective f
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have hxy : x = y := congrArg (fun p => p.1.val) he
  subst y
  have h : i.val = j.val := congrArg (fun p => p.2.val) he
  rw [Fin.ext h]

def inc (s t : Multiset α) : Occ s ↪ Occ (s+t) where
  toFun i := ⟨i.1, ⟨i.2.val, by
    rw [Multiset.count_add]
    exact i.2.isLt.trans_le (Nat.le_add_right _ _)⟩⟩
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have hxy : x = y := congrArg (fun p : Occ (s+t) => p.1) he
    subst y
    have h : i.val = j.val := congrArg (fun p : Occ (s+t) => p.2.val) he
    rw [Fin.ext h]

@[simp] theorem inc_item (s t : Multiset α) (i : Occ s) : (inc s t i).item = i.item := rfl

theorem item_mem_of_not_range (i : Occ (s+t)) (h : i ∉ Set.range (inc s t)) : i.item ∈ t := by
  rcases i with ⟨x,⟨n,hn⟩⟩
  change x ∈ t
  by_contra he
  have hs : n < s.count x := by
    simpa [Multiset.count_add, Multiset.count_eq_zero_of_notMem he] using hn
  exact h ⟨⟨x,⟨n,hs⟩⟩,rfl⟩

theorem occ_nonempty (h : s ≠ 0) : Nonempty (Occ s) := by
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero h
  exact ⟨⟨x,⟨0,Multiset.count_pos.mpr hx⟩⟩⟩

theorem Occ.weight_le (i : Occ s) (w : α → ℕ) : w i.item ≤ (s.map w).sum := by
  obtain ⟨u,e⟩ := Multiset.exists_cons_of_mem i.item_mem
  conv_rhs => rw [e, Multiset.map_cons, Multiset.sum_cons]
  exact Nat.le_add_right _ _

theorem Occ.pair_le (i j : Occ s) (h : i ≠ j) (w : α → ℕ) :
    w i.item + w j.item ≤ (s.map w).sum := by
  rcases i with ⟨x,i⟩
  rcases j with ⟨y,j⟩
  change w x + w y ≤ (s.map w).sum
  obtain ⟨u,e⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp
    (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
  have hy : y ∈ u := by
    apply Multiset.count_pos.mp
    by_cases he : y = x
    · subst y
      have hv : i.val ≠ j.val := fun eq => h (by rw [Fin.ext eq])
      have hi := i.isLt
      have hj := j.isLt
      have he' : s.count x = u.count x + 1 := by rw [e,Multiset.count_cons_self]
      omega
    · have he' : s.count y = u.count y := by rw [e, Multiset.count_cons_of_ne he]
      exact he' ▸ (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  obtain ⟨v,hv⟩ := Multiset.exists_cons_of_mem hy
  rw [e,hv]
  simp only [Multiset.map_cons,Multiset.sum_cons]
  omega

end
end Walsh.Rose

