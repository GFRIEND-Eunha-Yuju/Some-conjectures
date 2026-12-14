import Mathlib

/-!
In the signed equality of the two orbit expansions, a prescribed term must
lie in a minimal zero subsum. The height argument can then be applied to
that block. This step uses only the vanishing sum and the marked index.
-/

namespace Q472.Pairing.Minimal

/-- Every index of a finite zero sum belongs to a minimal nonempty zero sum. -/
theorem exists_block {ι V : Type*} [AddCommGroup V] (f : ι → V) (s : Finset ι)
    (hz : (∑ i ∈ s, f i) = 0) (a : ι) (ha : a ∈ s) :
    ∃ b : Finset ι, b ⊆ s ∧ a ∈ b ∧ (∑ i ∈ b, f i) = 0 ∧
      ∀ t : Finset ι, t ⊆ b → t.Nonempty → (∑ i ∈ t, f i) = 0 → t = b := by
  classical
  have hs : (s.powerset.filter fun u => a ∈ u ∧ (∑ i ∈ u, f i) = 0).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), ha, hz⟩⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image _ Finset.card hs
  obtain ⟨hbs, hab, hzb⟩ := Finset.mem_filter.mp hb
  have hsub : b ⊆ s := Finset.mem_powerset.mp hbs
  refine ⟨b, hsub, hab, hzb, ?_⟩
  have marked : ∀ u : Finset ι, u ⊆ b → a ∈ u → (∑ i ∈ u, f i) = 0 → u = b := by
    intro u hu hau hzu
    apply Finset.eq_of_subset_of_card_le hu
    exact hmin u (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (fun _ hi => hsub (hu hi)), hau, hzu⟩)
  intro t ht hne hzt
  by_cases hat : a ∈ t
  · exact marked t ht hat hzt
  · have hsum : (∑ i ∈ b \ t, f i) + (∑ i ∈ t, f i) = ∑ i ∈ b, f i :=
      Finset.sum_sdiff ht
    rw [hzt, add_zero, hzb] at hsum
    have hrest : b \ t = b :=
      marked (b \ t) (fun _ h => (Finset.mem_sdiff.mp h).1)
        (Finset.mem_sdiff.mpr ⟨hab, hat⟩) hsum
    obtain ⟨i, hi⟩ := hne
    have himem : i ∈ b \ t := by
      rw [hrest]
      exact ht hi
    exact ((Finset.mem_sdiff.mp himem).2 hi).elim

end Q472.Pairing.Minimal
