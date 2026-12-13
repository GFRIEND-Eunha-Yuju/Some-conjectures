import Mathlib

namespace Q404
open Finset

theorem injective_choices {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R]
    (h : ∀ i, Fintype.card α ≤ (Finset.univ.filter (R i)).card) :
    ∃ f : α → β, Function.Injective f ∧ ∀ i, R i (f i) := by
  let t := fun i => univ.filter (R i)
  have hc : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    exact (card_le_univ s).trans ((h i).trans (card_le_card (by
      intro y hy
      exact mem_biUnion.mpr ⟨i, hi, hy⟩)))
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  exact ⟨f, hf, fun i => (mem_filter.mp (hmem i)).2⟩

private noncomputable def eqvImage {α : Type} [Fintype α] {h : ℕ}
    (a : α → Fin h) (ha : Function.Injective a) :
    α ≃ {x : Fin h // x ∈ univ.image a} :=
  Equiv.ofBijective (fun i => ⟨a i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ he => ha (congrArg Subtype.val he), by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨i,rfl⟩⟩

theorem extend_assignment {α : Type} [Fintype α] {h K : ℕ} (a b : α → Fin h)
    (ha : Function.Injective a) (hb : Function.Injective b) (hk : Fintype.card α ≤ K)
    (E : Fin h → Fin h → Prop)
    (hall : ∀ L R : Finset (Fin h), L.card = R.card → L.card ≤ K →
      ∃ f : {x : Fin h // x ∉ L} ≃ {y : Fin h // y ∉ R}, ∀ x : {t : Fin h // t ∉ L}, E x (f x)) :
    ∃ p : Equiv.Perm (Fin h), (∀ i, p (a i) = b i) ∧
      (∀ x, (∀ i, a i ≠ x) → E x (p x)) := by
  obtain ⟨f,hf⟩ := hall (univ.image a) (univ.image b)
    (by rw [card_image_of_injective _ ha, card_image_of_injective _ hb])
    (by rwa [card_image_of_injective _ ha, card_univ])
  let e := (eqvImage a ha).symm.trans (eqvImage b hb)
  refine ⟨Equiv.subtypeCongr e f, ?_, ?_⟩
  · intro i
    have hi : a i ∈ univ.image a := mem_image.mpr ⟨i, mem_univ _, rfl⟩
    simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi]
    change ((eqvImage b hb) ((eqvImage a ha).symm ((eqvImage a ha) i))).val = b i
    rw [Equiv.symm_apply_apply]
    rfl
  · intro x hx
    have hh : x ∉ univ.image a := by
      intro hx'
      obtain ⟨i,_,he⟩ := mem_image.mp hx'
      exact hx i he
    simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hh]
    exact hf ⟨x,hh⟩

end Q404

