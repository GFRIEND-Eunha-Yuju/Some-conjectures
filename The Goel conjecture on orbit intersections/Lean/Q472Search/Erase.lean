module

public import Q472Search.Height

/-! Removing one term of a minimal zero sum, retaining all other occurrences. -/

public section

namespace Q472Search

private theorem lift_sublist {ι K : Type} (f : ι → K) (xs : List ι) (ys : List K)
    (h : ys.Sublist (xs.map f)) :
    ∃ zs : List ι, zs.Sublist xs ∧ ys = zs.map f := by
  induction xs generalizing ys with
  | nil =>
    rw [List.map_nil] at h
    cases h
    exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons a xs ih =>
    rw [List.map_cons] at h
    cases h
    · rename_i htail
      obtain ⟨zs, hzs, rfl⟩ := ih _ htail
      exact ⟨zs, List.Sublist.cons a hzs, rfl⟩
    · rename_i htail
      obtain ⟨zs, hzs, rfl⟩ := ih _ htail
      exact ⟨a :: zs, List.Sublist.cons_cons a hzs, rfl⟩

private theorem sum_indices {K ι : Type} [Field K] [DecidableEq ι]
    (f : ι → K) (xs : List ι) (h : xs.Nodup) :
    (xs.map f).sum = ∑ j ∈ xs.toFinset, f j := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp h
    have hmem : a ∉ xs.toFinset := by simpa only [List.mem_toFinset] using ha
    rw [List.map_cons, List.sum_cons, ih hxs, List.toFinset_cons, Finset.sum_insert hmem]

theorem erase_minimal {K ι : Type} [Field K] [DecidableEq ι]
    (t : ι → Kˣ) (b : Finset ι) (i : ι) (hi : i ∈ b)
    (hs : (∑ j ∈ b, (t j : K)) = 0)
    (hn : ∀ a : Finset ι, a ⊆ b → a.Nonempty → (∑ j ∈ a, (t j : K)) = 0 → a = b) :
    let xs := (b.erase i).toList.map fun j => (t j : K)
    (t i : K) + xs.sum = 0 ∧
      ∀ ys : List K, ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0 := by
  dsimp only
  constructor
  · have hfull : (b.erase i).toList.toFinset = b.erase i := by ext j; simp
    rw [sum_indices _ _ (Finset.nodup_toList _), hfull]
    exact (Finset.add_sum_erase b (fun j => (t j : K)) hi).trans hs
  · intro ys hsub hne hz
    obtain ⟨zs, hzs, rfl⟩ := lift_sublist (fun j => (t j : K)) _ _ hsub
    have hzsub : zs.toFinset ⊆ b.erase i := by
      intro j hj
      exact Finset.mem_toList.mp (hzs.subset (List.mem_toFinset.mp hj))
    have hnonempty : zs.toFinset.Nonempty := by
      cases zs with
      | nil => exact (hne rfl).elim
      | cons z zs => exact ⟨z, by simp⟩
    rw [sum_indices _ _ ((Finset.nodup_toList _).sublist hzs)] at hz
    have hminimal := hn zs.toFinset (hzsub.trans (Finset.erase_subset _ _)) hnonempty hz
    rw [hminimal] at hzsub
    exact (Finset.mem_erase.mp (hzsub hi)).1 rfl

end Q472Search
