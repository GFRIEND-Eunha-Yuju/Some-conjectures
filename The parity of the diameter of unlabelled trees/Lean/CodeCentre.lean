import TreeBase

namespace Walsh.Code

open Finset
open scoped Classical
noncomputable section

variable {α : Type*}

/-- A vertex centre of radius h+1 has at least two branches reaching that
radius. Remove the forests with no such branch, then the forests with
exactly one. -/
def central (A : ℕ → Finset α) (U V : ℕ → Finset (Multiset α)) (n : ℕ) :=
  U n \ (V n ∪ (range (n+1)).biUnion
    (fun k => ((A (n-k)) ×ˢ V k).image (fun p => p.1 ::ₘ p.2)))

theorem central_card (A : ℕ → Finset α) (U V : ℕ → Finset (Multiset α)) (h : ℕ)
    (u : ∀ n, ((U n).card : ℝ) = rLe n (h+1))
    (v : ∀ n, ((V n).card : ℝ) = rLe n h)
    (a : ∀ n, ((A n).card : ℝ) = rHeight n h)
    (sub : ∀ n, V n ⊆ U n)
    (add : ∀ i j x s, x ∈ A i → s ∈ V j → x ::ₘ s ∈ U (i+j))
    (avoid : ∀ i j x s, x ∈ A i → s ∈ V j → x ∉ s)
    (uniq : ∀ i j s, s ∈ V i → s ∈ V j → i = j)
    (n : ℕ) : ((central A U V n).card : ℝ) = cHeight n (h+1) := by
  let F := fun k => ((A (n-k)) ×ˢ V k).image (fun p => p.1 ::ₘ p.2)
  have recover {i j : ℕ} {x y : α} {s t : Multiset α}
      (hx : x ∈ A (n-i)) (ht : t ∈ V j)
      (e : x ::ₘ s = y ::ₘ t) : x = y ∧ s = t := by
    have hx' : x ∈ y ::ₘ t := e ▸ Multiset.mem_cons_self x s
    have hxy := (Multiset.mem_cons.mp hx').resolve_right (avoid _ _ _ _ hx ht)
    subst y
    exact ⟨rfl, by simpa using e⟩
  have each (k : ℕ) : (F k).card = (A (n-k)).card * (V k).card := by
    unfold F
    rw [card_image_of_injOn, card_product]
    rintro ⟨x,s⟩ hxs ⟨y,t⟩ hyt e
    exact Prod.ext (recover (mem_product.mp hxs).1 (mem_product.mp hyt).2 e).1
      (recover (mem_product.mp hxs).1 (mem_product.mp hyt).2 e).2
  have disj : Set.PairwiseDisjoint (↑(range (n+1)) : Set ℕ) F := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro s hi hj
    obtain ⟨⟨x,p⟩,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨y,q⟩,hq,e⟩ := mem_image.mp hj
    obtain ⟨hx,hp'⟩ := mem_product.mp hp
    obtain ⟨_,hq'⟩ := mem_product.mp hq
    have ep : p = q := (recover hx hq' e.symm).2
    exact hij (uniq i j p hp' (ep.symm ▸ hq'))
  have dj : Disjoint (V n) ((range (n+1)).biUnion F) := by
    refine disjoint_left.mpr ?_
    intro s hs hF
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hF
    obtain ⟨⟨x,t⟩,hp,rfl⟩ := mem_image.mp hk
    exact avoid _ _ _ _ (mem_product.mp hp).1 hs (Multiset.mem_cons_self x t)
  have incl : V n ∪ (range (n+1)).biUnion F ⊆ U n := by
    intro s hs
    rcases mem_union.mp hs with hv | hf
    · exact sub n hv
    obtain ⟨k,hk,hs'⟩ := mem_biUnion.mp hf
    obtain ⟨⟨x,t⟩,hp,rfl⟩ := mem_image.mp hs'
    have hx := add _ _ _ _ (mem_product.mp hp).1 (mem_product.mp hp).2
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk))] at hx
    exact hx
  change (((U n \ (V n ∪ (range (n+1)).biUnion F)).card : ℕ) : ℝ) = _
  rw [card_sdiff_of_subset incl, Nat.cast_sub (card_le_card incl),
      card_union_of_disjoint dj, card_biUnion disj, cHeight, rHeight]
  simp only [each, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, a, v, u, sum_rHeight]
  ring

end
end Walsh.Code
