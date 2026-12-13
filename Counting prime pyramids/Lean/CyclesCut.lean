import CyclesSuffix

namespace Q404
open Finset

def cutEdges (n : ℕ) (W : Finset (Fin n)) :=
  (W ×ˢ (univ \ W)).filter fun p =>
    p.1 ≠ p.2 ∧ Nat.Prime ((p.1.val + 1) + (p.2.val + 1))

private def sq (n h : ℕ) (X Y : Finset (Fin (n-h))) :=
  (X ×ˢ Y).filter fun p => Nat.Prime (2*(h+p.1.val)+2*(h+p.2.val)+3)

private lemma sq_card (n h : ℕ) (X Y : Finset (Fin (n-h))) :
    ((sq n h X Y).card : ℝ) = ∑ i ∈ X, ∑ j ∈ Y, suffix n h i j := by
  unfold sq suffix
  rw [card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, sum_filter, sum_product]

theorem suffix_cut (n h : ℕ) (hh : h ≤ n) (X Y : Finset (Fin (n-h)))
    (hx : X.card ≤ Y.card) (hs : n-h ≤ X.card+Y.card) :
    ∃ W : Finset (Fin (2*n)), (X.card : ℝ) ≤ min (W.card : ℝ) (↑(2*n : ℕ) - (W.card : ℝ)) ∧
    ((cutEdges (2*n) W).card : ℝ) ≤ (∑ i ∈ X, ∑ j ∈ Y, suffix n h i j) +
      (∑ i ∈ Xᶜ, ∑ j ∈ Yᶜ, suffix n h i j) + 2*(h:ℝ)*X.card := by
  let L : Fin (n-h) → Fin (2*n) := fun i => ⟨2*(h+i.val), by omega⟩
  let R : Fin (n-h) → Fin (2*n) := fun i => ⟨2*(h+i.val)+1, by omega⟩
  let W := X.image L ∪ Yᶜ.image R
  have hY : Yᶜ.card = n-h-Y.card := by rw [card_compl, Fintype.card_fin]
  have hy : Y.card ≤ n-h := by simpa using card_le_univ Y
  have hw : W.card ≤ X.card + Yᶜ.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hl : X.card ≤ W.card := by
    have hin : Function.Injective L := fun i j e => by
      have := congrArg Fin.val e
      dsimp [L] at this
      exact Fin.ext (by omega)
    rw [← card_image_of_injective X hin]
    exact card_le_card subset_union_left
  refine ⟨W, le_min (by exact_mod_cast hl) (by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show X.card + W.card ≤ 2*n by omega)), ?_⟩
  let E := (sq n h X Y).image (fun p => (L p.1,R p.2))
  let F := (sq n h Xᶜ Yᶜ).image (fun p => (R p.2,L p.1))
  let g : Fin (2*n) × Fin h → Fin (2*n) × Fin (2*n) :=
    fun p => (p.1, ⟨2*p.2.val + (1-p.1.val%2), by omega⟩)
  let B := (W ×ˢ (univ : Finset (Fin h))).image g
  have sub : cutEdges (2*n) W ⊆ (E ∪ F) ∪ B := by
    rintro ⟨u,v⟩ he
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp he).1
    have hvw := (mem_sdiff.mp hv).2
    obtain ⟨hne,hp⟩ := (mem_filter.mp he).2
    change u ≠ v at hne
    change Nat.Prime (u.val+1+(v.val+1)) at hp
    have huv : u.val ≠ v.val := fun e => hne (Fin.ext e)
    have hpodd := hp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at hpodd
    apply mem_union.mpr
    by_cases hvsmall : v.val < 2*h
    · right
      let a : Fin h := ⟨v.val/2, by omega⟩
      refine mem_image.mpr ⟨(u,a), mem_product.mpr ⟨hu,mem_univ _⟩, ?_⟩
      refine Prod.ext rfl ?_
      apply Fin.ext
      dsimp [g,a]
      omega
    left
    let b : Fin (n-h) := ⟨v.val/2-h, by omega⟩
    apply mem_union.mpr
    rcases mem_union.mp hu with h | h
    · left
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      dsimp [L] at hp hpodd
      have eb : R b = v := Fin.ext (by dsimp [R,b]; omega)
      have hb : b ∈ Y := by
        by_contra hab
        exact hvw (mem_union_right _ (mem_image.mpr ⟨b,mem_compl.mpr hab,eb⟩))
      refine mem_image.mpr ⟨(i,b), mem_filter.mpr ⟨mem_product.mpr ⟨hi,hb⟩, ?_⟩,
        Prod.ext rfl eb⟩
      convert hp using 1
      dsimp [b]
      omega
    · right
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      dsimp [R] at hp hpodd
      have eb : L b = v := Fin.ext (by dsimp [L,b]; omega)
      have hb : b ∈ Xᶜ := mem_compl.mpr fun hab =>
        hvw (mem_union_left _ (mem_image.mpr ⟨b,hab,eb⟩))
      refine mem_image.mpr ⟨(b,i), mem_filter.mpr ⟨mem_product.mpr ⟨hb,hi⟩, ?_⟩,
        Prod.ext rfl eb⟩
      convert hp using 1
      dsimp [b]
      omega
  rw [← sq_card, ← sq_card]
  have hb : B.card ≤ 2*h*X.card := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fin]
    calc
      _ ≤ (2*X.card)*h := Nat.mul_le_mul_right h (by omega)
      _ = _ := by ring
  exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (show E.card ≤ (sq n h X Y).card from card_image_le)
      (show F.card ≤ (sq n h Xᶜ Yᶜ).card from card_image_le))) hb))

end Q404

