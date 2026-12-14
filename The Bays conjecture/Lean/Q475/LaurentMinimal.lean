import Mathlib

namespace Q475

/-- A zero sum with a nonzero term contains a nondegenerate zero subsum
with two distinct indices. -/
theorem laurent_minimal_subset {A F : Type*} [Field F] (f : A → F) (S : Finset A)
    (hne : ∃ a ∈ S, f a ≠ 0) (he : (∑ a ∈ S, f a) = 0) :
    ∃ T : Finset A, T ⊆ S ∧ T.Nonempty ∧ (∑ a ∈ T, f a) = 0 ∧
      (∀ R : Finset A, R ⊂ T → R.Nonempty → (∑ a ∈ R, f a) ≠ 0) ∧
      ∃ v ∈ T, ∃ w ∈ T, v ≠ w := by
  classical
  let support := S.filter (fun a => f a ≠ 0)
  have hsub : support ⊆ S := Finset.filter_subset _ _
  have hs : support.Nonempty := by
    obtain ⟨a, ha, hfa⟩ := hne
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hfa⟩⟩
  have hsum : (∑ a ∈ support, f a) = 0 := by
    refine (Finset.sum_subset hsub ?_).trans he
    intro a ha h
    by_contra hfa
    exact h (Finset.mem_filter.mpr ⟨ha, hfa⟩)
  let candidates := support.powerset.filter
    (fun T => T.Nonempty ∧ (∑ a ∈ T, f a) = 0)
  have hc : candidates.Nonempty :=
    ⟨support, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by exact fun _ h => h), hs, hsum⟩⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image candidates Finset.card hc
  obtain ⟨hTsub, hTne, hTsum⟩ := Finset.mem_filter.mp hT
  have hTs : T ⊆ support := Finset.mem_powerset.mp hTsub
  refine ⟨T, fun _ h => hsub (hTs h), hTne, hTsum, ?_, ?_⟩
  · intro R hR hRne hRsum
    have hRs : R ⊆ support := fun _ h => hTs (hR.1 h)
    have hRc : R ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRs, hRne, hRsum⟩
    exact (not_lt_of_ge (hmin R hRc)) (Finset.card_lt_card hR)
  · obtain ⟨v, hv⟩ := hTne
    refine ⟨v, hv, ?_⟩
    by_contra h
    have hsingle : T = {v} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, ?_⟩
      intro w hw
      by_contra hwv
      exact h ⟨w, hw, Ne.symm hwv⟩
    have hfv : f v ≠ 0 := (Finset.mem_filter.mp (hTs hv)).2
    rw [hsingle, Finset.sum_singleton] at hTsum
    exact hfv hTsum

theorem laurent_minimal {A F : Type*} [Field F] (f : A → F) (S : Finset A)
    (hne : ∃ a ∈ S, f a ≠ 0) (he : (∑ a ∈ S, f a) = 0) :
    ∃ T : Finset A, T.Nonempty ∧ (∑ a ∈ T, f a) = 0 ∧
      (∀ R : Finset A, R ⊂ T → R.Nonempty → (∑ a ∈ R, f a) ≠ 0) ∧
      ∃ v ∈ T, ∃ w ∈ T, v ≠ w := by
  obtain ⟨T, _, h⟩ := laurent_minimal_subset f S hne he
  exact ⟨T, h⟩

end Q475
