import PositiveBoundaryDepth

open Q478.Cover
namespace Positive
variable {G : Type} [Group G] {n : ℕ}

theorem no_cancel_of_character {T : Fin n → G} (a : Fin n → ℕ)
    (χ : G →* Multiplicative ℤ)
    (hs : ∀ i, 0 ≤ (χ (T i)).toAdd)
    (hp : ∃ i, 0 < a i ∧ 0 < (χ (T i)).toAdd) :
    monodromyWord T a ≠ 1 := by
  have hsum : (χ (monodromyWord T a)).toAdd =
      ∑ i, a i • (χ (T i)).toAdd := by
    unfold monodromyWord
    rw [map_list_prod, List.map_ofFn]
    simp [Function.comp_def, List.prod_ofFn, toAdd_prod]
  have hpos : 0 < ∑ i, a i • (χ (T i)).toAdd := by
    obtain ⟨i,hi,ht⟩ := hp
    apply Finset.sum_pos' (fun j _ => by
      rw [nsmul_eq_mul]; exact mul_nonneg (by positivity) (hs j))
    refine ⟨i,Finset.mem_univ _,?_⟩
    rw [nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast hi) ht
  intro h
  rw [h, map_one] at hsum
  exact hpos.ne hsum

end Positive
