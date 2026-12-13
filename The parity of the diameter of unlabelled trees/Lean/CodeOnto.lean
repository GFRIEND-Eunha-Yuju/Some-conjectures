import CodeCentre
import CodePairs

namespace Walsh.Code
open Finset
open scoped Classical

theorem central_onto {α : Type} (A : ℕ → Finset α) (U V : ℕ → Finset (Multiset α))
    (w : α → ℕ) (P : α → Prop)
    (a : ∀ n x, x ∈ A n ↔ w x = n ∧ ¬P x)
    (u : ∀ n t, t ∈ U n ↔ (t.map w).sum + 1 = n)
    (v : ∀ n t, t ∈ V n ↔ (t.map w).sum + 1 = n ∧ ∀ x ∈ t, P x)
    (n : ℕ) (t : Multiset α) (ht : t ∈ central A U V n) :
    ∃ k ≤ n, ∃ x y : α, ∃ z ∈ U k, s(x,y) ∈ pairs A (n-k) ∧ t = x ::ₘ y ::ₘ z := by
  obtain ⟨hU,hbad⟩ := mem_sdiff.mp ht
  have hw := (u n t).mp hU
  have ex : ∃ x ∈ t, ¬P x := by
    by_contra! hh
    exact hbad (mem_union.mpr (.inl ((v n t).mpr ⟨hw,hh⟩)))
  obtain ⟨x,hx,hxp⟩ := ex
  obtain ⟨z,rfl⟩ := Multiset.exists_cons_of_mem hx
  simp only [Multiset.map_cons, Multiset.sum_cons] at hw
  have ex' : ∃ y ∈ z, ¬P y := by
    by_contra! hh
    apply hbad
    refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨(z.map w).sum + 1,
      mem_range.mpr (by omega), mem_image.mpr ⟨(x,z),mem_product.mpr ⟨?_,?_⟩,rfl⟩⟩))
    · exact (a _ x).mpr ⟨by omega,hxp⟩
    · exact (v _ z).mpr ⟨rfl,hh⟩
  obtain ⟨y,hy,hyp⟩ := ex'
  obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hy
  simp only [Multiset.map_cons, Multiset.sum_cons] at hw
  refine ⟨(s'.map w).sum + 1,by omega,x,y,s',(u _ _).mpr rfl,?_,rfl⟩
  exact (mem_pairs _ _ _ _).mpr ⟨w x,by omega,(a _ _).mpr ⟨rfl,hxp⟩,
    (a _ _).mpr ⟨by omega,hyp⟩⟩

end Walsh.Code
