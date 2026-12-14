import Mathlib

namespace Q473.ModelBridge

/-- Lift a tuple one coordinate at a time. Right multiplication by a separator
preserves the chosen value and all previously vanishing coordinates. -/
theorem surjective_pi_of_separates {L A T I : Type} [Field L] [Ring A] [Ring T]
    [Algebra L A] [Algebra L T] [Fintype I] (f : A →ₐ[L] (I → T))
    (h : ∀ i, Function.Surjective (fun x => f x i))
    (sep : ∀ i j : I, i ≠ j → ∃ a : A, f a i = 1 ∧ f a j = 0) :
    Function.Surjective f := by
  classical
  intro y
  have liftAt (i : I) (s : Finset I) :
      i ∉ s → ∃ x : A, f x i = y i ∧ ∀ j ∈ s, f x j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨x, hx⟩ := h i (y i)
      exact ⟨x, hx, fun j hj => (Finset.notMem_empty j hj).elim⟩
    | insert j s _ ih =>
      intro hi
      rw [Finset.mem_insert, not_or] at hi
      obtain ⟨x, hx, hz⟩ := ih hi.2
      obtain ⟨a, hai, haj⟩ := sep i j hi.1
      refine ⟨x * a, ?_, ?_⟩
      · rw [map_mul, Pi.mul_apply, hx, hai, mul_one]
      · intro k hk
        rw [map_mul, Pi.mul_apply]
        rcases Finset.mem_insert.mp hk with rfl | hks
        · rw [haj, mul_zero]
        · rw [hz k hks, zero_mul]
  choose x hx hz using fun i : I =>
    liftAt i (Finset.univ.erase i) (Finset.notMem_erase i _)
  refine ⟨∑ i, x i, ?_⟩
  funext i
  rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single i]
  · exact hx i
  · intro j hji
    exact hz j i (Finset.mem_erase_of_ne_of_mem hji.symm (Finset.mem_univ i))

end Q473.ModelBridge
