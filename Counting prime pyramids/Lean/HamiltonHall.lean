import HamiltonBase

namespace Q404

open scoped Classical
open Finset

private lemma remaining_card {α : Type} [Fintype α] (L : Finset α) :
    Fintype.card {x : α // x ∉ L} = Fintype.card α - L.card := by
  rw [Fintype.card_subtype_compl (fun x => x ∈ L)]
  simp

theorem Robust.matching {α : Type} [Fintype α] {E : α → α → Prop} {ν τ γ : ℝ}
    (hr : Robust E ν τ) (ho : MinDegree E γ) (hi : MinDegree (flip E) γ)
    (L R : Finset α) (he : L.card = R.card) (hd : (R.card : ℝ) < ν * Fintype.card α)
    (hg : τ + ν ≤ γ) :
    ∃ f : {x : α // x ∉ L} ≃ {y : α // y ∉ R}, ∀ x, E x.val (f x).val := by
  have equal : Fintype.card {x : α // x ∉ L} = Fintype.card {y : α // y ∉ R} := by
    rw [remaining_card, remaining_card, he]
  let r : {x : α // x ∉ L} → {y : α // y ∉ R} → Prop := fun x y => E x y
  suffices ∃ f : {x : α // x ∉ L} → {y : α // y ∉ R}, Function.Injective f ∧
      ∀ x, r x (f x) by
    obtain ⟨f, hf, hr'⟩ := this
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
      ⟨hf, equal⟩), hr'⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp
  intro A
  let X := A.image Subtype.val
  let B := univ.filter (fun y => ∃ x ∈ A, r x y)
  change A.card ≤ B.card
  have hx : X.card = A.card := card_image_of_injective _ Subtype.val_injective
  have hg' := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  have bound : ∀ Y : Finset α, (∀ y ∈ Y, ∃ x ∈ X, E x y) →
      Y.card ≤ B.card + R.card := by
    intro Y hY
    have hs : Y ⊆ B.image Subtype.val ∪ R := by
      intro y hy
      by_cases h : y ∈ R
      · exact mem_union_right _ h
      obtain ⟨x, hxx, hxy⟩ := hY y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hxx
      exact mem_union_left _ (mem_image.mpr ⟨⟨y,h⟩,
        mem_filter.mpr ⟨mem_univ _, a, ha, hxy⟩, rfl⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right card_image_le _))
  by_cases hsmall : (X.card : ℝ) < τ * Fintype.card α
  · by_cases h : X.Nonempty
    · obtain ⟨x,hx'⟩ := h
      have hb := bound (univ.filter (E x)) (fun y hy => ⟨x,hx',(mem_filter.mp hy).2⟩)
      have hbr : ((univ.filter (E x)).card : ℝ) ≤ B.card + (R.card : ℝ) := by exact_mod_cast hb
      rw [← hx]
      apply (Nat.cast_le (α := ℝ)).mp
      linarith [ho x]
    · rw [← hx, not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _
  by_cases hmid : (X.card : ℝ) ≤ (1 - τ) * Fintype.card α
  · let Y := univ.filter fun j => ν * Fintype.card α ≤ ((X.filter fun i => E i j).card : ℝ)
    have hb : Y.card ≤ B.card + R.card := by
      apply bound
      intro y hy
      have hy' := (mem_filter.mp hy).2
      have hp : 0 < (X.filter fun i => E i y).card := by
        apply (Nat.cast_pos (α := ℝ)).mp
        exact lt_of_le_of_lt (Nat.cast_nonneg _) (hd.trans_le hy')
      obtain ⟨x,hx'⟩ := card_pos.mp hp
      exact ⟨x,mem_filter.mp hx'⟩
    have hy' : (X.card : ℝ) + ν * Fintype.card α ≤ Y.card := hr X (not_lt.mp hsmall) hmid
    have hb' : (Y.card : ℝ) ≤ B.card + (R.card : ℝ) := by exact_mod_cast hb
    rw [← hx]
    apply (Nat.cast_le (α := ℝ)).mp
    linarith
  have hall : B = univ := by
    apply eq_univ_of_forall
    intro y
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra h
    let Y := univ.filter (flip E y.val)
    have hdj : Disjoint X Y := by
      apply disjoint_left.mpr
      intro x hx' hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx'
      exact h ⟨a,ha,(mem_filter.mp hy).2⟩
    have hsum : X.card + Y.card ≤ Fintype.card α := by
      rw [← card_union_of_disjoint hdj]
      exact card_le_univ _
    have hs : (X.card : ℝ) + Y.card ≤ Fintype.card α := by exact_mod_cast hsum
    have hy' : γ * Fintype.card α ≤ (Y.card : ℝ) := hi y
    linarith [Nat.cast_nonneg (α := ℝ) R.card]
  rw [hall, card_univ, ← equal]
  exact card_le_univ _

theorem Robust.perfect {α : Type} [Fintype α] {E : α → α → Prop} {ν τ γ : ℝ}
    (hr : Robust E ν τ) (ho : MinDegree E γ) (hi : MinDegree (flip E) γ)
    (hd : 0 < ν * Fintype.card α) (hg : τ + ν ≤ γ) :
    ∃ f : Equiv.Perm α, ∀ x, E x (f x) := by
  obtain ⟨f, hf⟩ := hr.matching ho hi ∅ ∅ rfl (by simpa using hd) hg
  let e : α ≃ {x : α // x ∉ (∅ : Finset α)} :=
    ⟨fun x => ⟨x, by simp⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  exact ⟨(e.trans f).trans e.symm, fun x => hf (e x)⟩

end Q404

