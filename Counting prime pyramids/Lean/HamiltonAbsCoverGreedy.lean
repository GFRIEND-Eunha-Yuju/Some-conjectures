import HamiltonBase

namespace Q404
open scoped Classical
open Finset

private theorem greedyOne {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (R : α → β → Prop) (γ : ℝ) (hg : 0 < γ)
    (hR : ∀ p, γ * Fintype.card α ≤ ((univ.filter fun a => R a p).card : ℝ))
    (F : Finset α) (hF : 2 * (F.card : ℝ) ≤ γ * Fintype.card α)
    (hn : 0 < Fintype.card α) (w : β → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hne : Nonempty β) :
    ∃ u : α, u ∉ F ∧ γ / 2 * (∑ p, w p) ≤ ∑ p, if R u p then w p else 0 := by
  let S := univ \ F
  have bound (p : β) : γ / 2 * Fintype.card α ≤ ((S.filter fun a => R a p).card : ℝ) := by
    have sub : (univ.filter fun a => R a p) ⊆ (S.filter fun a => R a p) ∪ F := by
      intro a ha
      by_cases h : a ∈ F
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_filter.mp ha).2⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    have hc : ((univ.filter fun a => R a p).card : ℝ) ≤
        ((S.filter fun a => R a p).card : ℝ) + F.card := by exact_mod_cast h
    linarith [hR p]
  obtain ⟨p⟩ := hne
  have hS : S.Nonempty := by
    apply card_pos.mp
    apply lt_of_lt_of_le _ (card_filter_le S (fun a => R a p))
    have b : (0:ℝ) < ((S.filter fun a => R a p).card : ℝ) := lt_of_lt_of_le (by positivity) (bound p)
    exact_mod_cast b
  let f := fun a => ∑ p, if R a p then w p else 0
  obtain ⟨u, hu, hm⟩ := exists_max_image S f hS
  refine ⟨u, (mem_sdiff.mp hu).2, ?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card α by positivity)
  calc
    _ = ∑ p, (γ / 2 * Fintype.card α) * w p := by rw [← mul_sum]; ring
    _ ≤ ∑ p, ∑ a ∈ S, if R a p then w p else 0 := by
      apply sum_le_sum
      intro q _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (bound q) (hw q)
    _ = ∑ a ∈ S, f a := sum_comm
    _ ≤ ∑ _a ∈ S, f u := sum_le_sum hm
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S)
        (show 0 ≤ f u by exact sum_nonneg fun i _ => by split <;> simp [hw])

theorem greedyPair {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop)
    (γ : ℝ) (ho : MinDegree E γ) (hi : MinDegree (flip E) γ) (hg : 0 < γ)
    (F : Finset α) (hF : 2 * ((F.card : ℝ) + 1) ≤ γ * Fintype.card α)
    (w : α × α → ℝ) (hw : ∀ p, 0 < w p) :
    ∃ u v : α, u ∉ F ∧ v ∉ F ∧ u ≠ v ∧ γ^2 / 4 * (∑ p, w p) ≤
      ∑ p, if E u p.1 ∧ E p.2 v then w p else 0 := by
  have hn : 0 < Fintype.card α := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hF
    simp at hF
    linarith [Nat.cast_nonneg (α := ℝ) F.card]
  haveI : Nonempty α := Fintype.card_pos_iff.mp hn
  obtain ⟨u, hu, h1⟩ := greedyOne (fun a (p : α × α) => E a p.1) γ hg
    (fun p => hi p.1) F (by linarith) hn w (fun p => (hw p).le) inferInstance
  have hc : 2 * ((insert u F).card : ℝ) ≤ γ * Fintype.card α := by
    rw [card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]; exact hF
  obtain ⟨v, hv, h2⟩ := greedyOne (fun b (p : α × α) => E p.2 b) γ hg
    (fun p => ho p.2) (insert u F) hc hn (fun p => if E u p.1 then w p else 0)
    (fun p => by split <;> simp [(hw p).le]) inferInstance
  refine ⟨u, v, fun h => hu h, fun h => hv (mem_insert_of_mem h),
    fun h => hv (mem_insert.mpr (Or.inl h.symm)), ?_⟩
  rw [show γ^2 / 4 * (∑ p, w p) = γ / 2 * (γ / 2 * (∑ p, w p)) by ring]
  apply le_trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
  apply sum_le_sum
  intro p _
  by_cases a : E u p.1 <;> by_cases b : E p.2 v <;> simp [a,b]
end Q404
