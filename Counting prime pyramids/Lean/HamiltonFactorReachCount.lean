import HamiltonBase

namespace Q404

open scoped Classical

theorem reach_count {α : Type} [Fintype α] (E : α → α → Prop) (S T : Finset α)
    (f : α → Finset α) (ν d : ℝ) (hd : 0 ≤ d)
    (hf : ∀ i ∈ S, ((f i).card : ℝ) ≤ d)
    (he : ∀ i ∈ S, ∀ j ∈ T, E i j → j ∈ f i)
    (ht : ∀ j ∈ T, ν * Fintype.card α ≤ ((S.filter fun i => E i j).card : ℝ)) :
    (T.card : ℝ) * (ν * Fintype.card α) ≤ Fintype.card α * d := by
  calc
    _ = ∑ _j ∈ T, ν * Fintype.card α := by simp
    _ ≤ ∑ j ∈ T, ((S.filter fun i => E i j).card : ℝ) := Finset.sum_le_sum ht
    _ = ∑ j ∈ T, ∑ i ∈ S, if E i j then (1 : ℝ) else 0 := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ i ∈ S, ∑ j ∈ T, if E i j then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ S, d := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hs : (T.filter fun j => E i j) ⊆ f i := by
        intro j hj
        obtain ⟨hjT, hij⟩ := Finset.mem_filter.mp hj
        exact he i hi j hjT hij
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hs)) (hf i hi)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ S)) hd

end Q404
