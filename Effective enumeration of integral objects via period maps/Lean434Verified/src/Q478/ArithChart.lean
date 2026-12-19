import Mathlib.RingTheory.Ideal.Maps

namespace Q478.Arith

variable {R K : Type*} [CommRing R] [Field K]

/-- The Jacobian minors generate the unit ideal on a smooth affine chart. -/
theorem minor_nonzero_at_point (minors : List R)
    (smooth : Ideal.span {d | d ∈ minors} = (⊤ : Ideal R)) (x : R →+* K) :
    ∃ d ∈ minors, x d ≠ 0 := by
  by_contra h
  have hs : Ideal.span {d | d ∈ minors} ≤ RingHom.ker x := by
    refine Ideal.span_le.mpr ?_
    intro d hd
    exact RingHom.mem_ker.mpr (Classical.byContradiction fun hn => h ⟨d, hd, hn⟩)
  rw [smooth] at hs
  have h1 : x 1 = 0 := RingHom.mem_ker.mp (hs (show (1 : R) ∈ (⊤ : Ideal R) from trivial))
  exact one_ne_zero ((map_one x).symm.trans h1)

/-- A unit-ideal test on the chart with an inverse adjoined decides whether
the corresponding distinguished open is nonempty. The point used for the
termination proof is never an argument to the search. -/
theorem find_minor (minors : List R) (test : R → Bool)
    (ht : ∀ d, test d = true ↔ ∃ x : R →+* K, x d ≠ 0)
    (nonempty : Nonempty (R →+* K))
    (smooth : Ideal.span {d | d ∈ minors} = (⊤ : Ideal R)) :
    ∃ d, minors.find? test = some d ∧ d ∈ minors ∧ ∃ x : R →+* K, x d ≠ 0 := by
  obtain ⟨x⟩ := nonempty
  obtain ⟨d, hd, hx⟩ := minor_nonzero_at_point minors smooth x
  have hex : ∃ d ∈ minors, test d = true := ⟨d, hd, (ht d).mpr ⟨x, hx⟩⟩
  clear smooth hd
  induction minors with
  | nil => simp at hex
  | cons a l ih =>
    by_cases ha : test a = true
    · exact ⟨a, by simp [ha], by simp, (ht a).mp ha⟩
    · obtain ⟨b, hb, hm, he⟩ := ih (by
        obtain ⟨b, hm, hb⟩ := hex
        rcases List.mem_cons.mp hm with rfl | hm
        · exact (ha hb).elim
        · exact ⟨b, hm, hb⟩)
      exact ⟨b, by simp [ha, hb], List.mem_cons_of_mem _ hm, he⟩

end Q478.Arith
