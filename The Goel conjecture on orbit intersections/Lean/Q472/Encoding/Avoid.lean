import Mathlib

/-!
For linear combinations of two coordinates we need a single scalar that
preserves all simultaneous zeros in a finite family. The list of possible
scalars depends only on the size of the family.
-/

namespace Q472.Encoding.Avoid

noncomputable def candidates (K : Type*) [Field K] (S : Type*) [Fintype S] :
    Finset K := by
  classical
  exact (Finset.range (Fintype.card S + 1)).image (fun n : ℕ => (n : K))

lemma mem_candidates_iff (K S : Type*) [Field K] [Fintype S] (x : K) :
    x ∈ candidates K S ↔ ∃ n : ℕ, n < Fintype.card S + 1 ∧ (n : K) = x := by
  classical
  simp only [candidates, Finset.mem_image, Finset.mem_range]

theorem exists_good {K S : Type*} [Field K] [CharZero K] [Fintype S]
    (u v : S → K) :
    ∃ t ∈ candidates K S, ∀ s, u s + t * v s = 0 ↔ u s = 0 ∧ v s = 0 := by
  classical
  have hinj : Function.Injective (fun n : ℕ => (n : K)) := by
    intro a b hab
    change (a : K) = (b : K) at hab
    exact_mod_cast hab
  have hcard : (candidates K S).card = Fintype.card S + 1 := by
    rw [candidates, Finset.card_image_of_injective _ hinj, Finset.card_range]
  let bad := Finset.univ.image (fun s => -u s / v s)
  have hbad : bad.card ≤ Fintype.card S := by
    exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  have hex : ∃ t ∈ candidates K S, t ∉ bad := by
    by_contra! h
    have hsub : candidates K S ⊆ bad := fun t ht => h t ht
    have hle := (Finset.card_le_card hsub).trans hbad
    rw [hcard] at hle
    exact (Nat.not_succ_le_self _) hle
  obtain ⟨t, ht, havoid⟩ := hex
  refine ⟨t, ht, fun s => ?_⟩
  constructor
  · intro h
    by_cases hv : v s = 0
    · exact ⟨by simpa only [hv, mul_zero, add_zero] using h, hv⟩
    · exfalso
      apply havoid
      refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
      apply (div_eq_iff hv).mpr
      calc
        -u s = t * v s - (u s + t * v s) := by ring
        _ = t * v s := by rw [h, sub_zero]
  · rintro ⟨hu, hv⟩
    rw [hu, hv, mul_zero, add_zero]

end Q472.Encoding.Avoid
