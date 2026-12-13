import HamiltonBase

namespace Q404

open scoped Classical
open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {E : α → α → Prop} {ν τ γ : ℝ}

private theorem delete_loss (S X : Finset α) (Y : Finset {x // x ∉ S})
    (h : ∀ i ∈ X, ∀ hi : i ∉ S, (⟨i,hi⟩ : {x // x ∉ S}) ∈ Y) :
    (X.card : ℝ) ≤ Y.card + (S.card : ℝ) := by
  let e : {x // x ∉ S} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have sub : X ⊆ Y.map e ∪ S := by
    intro i hi
    by_cases hs : i ∈ S
    · exact mem_union_right _ hs
    exact mem_union_left _ (mem_map.mpr ⟨⟨i,hs⟩, h i hi hs, rfl⟩)
  have card := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map] at card
  exact_mod_cast card

theorem survivors_bound (S : Finset α)
    (hs : (S.card : ℝ) ≤ ν * Fintype.card α / 2) (ht : ν ≤ τ)
    (hg : τ ≤ γ / 16) (hγ : γ < 1) :
    (Fintype.card α : ℝ) ≤ 2 * Fintype.card {x // x ∉ S} ∧
    (Fintype.card {x // x ∉ S} : ℝ) ≤ Fintype.card α := by
  have step := delete_loss S univ univ (by intros; exact mem_univ _)
  rw [card_univ, card_univ] at step
  constructor
  · have le := mul_le_mul_of_nonneg_right (show ν ≤ 1 by linarith) (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
    linarith
  · exact_mod_cast Fintype.card_le_of_injective (fun i : {x // x ∉ S} => i.val) Subtype.val_injective

theorem Robust.delete (hr : Robust E ν τ) (S : Finset α)
    (hs : (S.card : ℝ) ≤ ν * Fintype.card α / 2)
    (hv : 0 < ν) (ht : ν ≤ τ) (hg : τ ≤ γ / 16) (hγ : γ < 1) :
    Robust (fun i j : {x // x ∉ S} => E i j) (ν/2) (2*τ) := by
  intro X hlo hhi
  obtain ⟨low,up⟩ := survivors_bound S hs ht hg hγ
  let e : {x // x ∉ S} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have bound := hr (X.map e) (by
      rw [card_map]
      linarith only [hlo, mul_le_mul_of_nonneg_left low (hv.le.trans ht)]) (by
      rw [card_map]
      linarith only [hhi, up, mul_le_mul_of_nonneg_left low (hv.le.trans ht)])
  rw [card_map] at bound
  let Y := univ.filter fun j : {x // x ∉ S} =>
    ν/2 * Fintype.card {x // x ∉ S} ≤ ((X.filter fun i => E i.val j.val).card : ℝ)
  refine le_trans ?_ (le_refl (Y.card : ℝ))
  have loss := delete_loss S (univ.filter fun j =>
    ν * Fintype.card α ≤ (((X.map e).filter fun i => E i j).card : ℝ)) Y (by
      intro i hi hiS
      have t := (mem_filter.mp hi).2
      have eq : (X.map e).filter (fun k => E k i) = (X.filter fun k => E k.val i).map e := by
        ext k
        simp only [mem_filter, mem_map]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hak⟩
          exact ⟨a, ⟨ha,hak⟩, rfl⟩
        · rintro ⟨a, ⟨ha,hak⟩, rfl⟩
          exact ⟨⟨a,ha,rfl⟩,hak⟩
      rw [eq, card_map] at t
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change ν/2 * Fintype.card {x // x ∉ S} ≤ ((X.filter fun k => E k.val i).card : ℝ)
      linarith only [mul_le_mul_of_nonneg_left up hv.le, t,
        mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) (Fintype.card α))])
  linarith only [hs, loss, bound, mul_le_mul_of_nonneg_left up hv.le]

theorem MinDegree.delete (hr : MinDegree E γ) (S : Finset α)
    (hs : (S.card : ℝ) ≤ ν * Fintype.card α / 2)
    (hv : 0 < ν) (ht : ν ≤ τ) (hg : τ ≤ γ / 16) (hγ : γ < 1) :
    MinDegree (fun i j : {x // x ∉ S} => E i j) (γ/2) := by
  intro i
  obtain ⟨_,up⟩ := survivors_bound S hs ht hg hγ
  have loss := delete_loss S (univ.filter (E i.val))
    (univ.filter fun j : {x // x ∉ S} => E i.val j.val) (by
      intro j hj hjS
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
  have le := mul_le_mul_of_nonneg_right (show ν ≤ γ by linarith)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  linarith only [hs, hr i.val, loss, le, mul_le_mul_of_nonneg_left up (show 0 ≤ γ by linarith)]

end Q404

