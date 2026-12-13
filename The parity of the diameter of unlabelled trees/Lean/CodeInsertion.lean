import CodeCentre
import CodePairs

namespace Walsh.Code
open Finset
open scoped Classical
variable {α : Type} {A : ℕ → Finset α} {U V : ℕ → Finset (Multiset α)}

private theorem recover_branch {x y z : α} {s t : Multiset α}
    (hx : x ∉ t) (hy : y ∉ t)
    (e : x ::ₘ y ::ₘ s = z ::ₘ t) : False := by
  have hx' : x ∈ z ::ₘ t := e ▸ Multiset.mem_cons_self x _
  have h := (Multiset.mem_cons.mp hx').resolve_right hx
  subst z
  have ht : y ::ₘ s = t := by simpa using e
  exact hy (ht ▸ Multiset.mem_cons_self y s)

private theorem pair_add (x y : α) (s : Multiset α) :
    s(x,y).toMultiset + s = x ::ₘ y ::ₘ s := by
  change (x ::ₘ y ::ₘ (0 : Multiset α)) + s = _
  simp

/-- Even when some branches have equal height or are isomorphic, inserting
an unordered pair of longest branches yields a vertex-centred tree. -/
theorem insert_central
    (add : ∀ i j x s, x ∈ A i → s ∈ U j → x ::ₘ s ∈ U (i+j))
    (avoid : ∀ i j x s, x ∈ A i → s ∈ V j → x ∉ s)
    {m k : ℕ} {p : Sym2 α} {s : Multiset α}
    (hp : p ∈ pairs A m) (hs : s ∈ U k) :
    p.toMultiset + s ∈ central A U V (m+k) := by
  induction p using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨i,hi,hx,hy⟩ := (mem_pairs A m x y).mp hp
    rw [pair_add]
    apply mem_sdiff.mpr
    constructor
    · have ha := add _ _ _ _ hx (add _ _ _ _ hy hs)
      rwa [show i+(m-i+k) = m+k by omega] at ha
    · intro bad
      rcases mem_union.mp bad with hv | hv
      · exact avoid _ _ _ _ hx hv (Multiset.mem_cons_self x _)
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
      obtain ⟨⟨z,t⟩,ht,e⟩ := mem_image.mp hj
      have ht' := (mem_product.mp ht).2
      exact recover_branch (avoid _ _ _ _ hx ht') (avoid _ _ _ _ hy ht') e.symm

/-- For a shorter remaining forest, the two highest branches may be
recovered as an unordered pair, including the multiplicity-two case. -/
theorem insertion_injective
    (avoid : ∀ i j x s, x ∈ A i → s ∈ V j → x ∉ s)
    {m k m' k' : ℕ} {p q : Sym2 α} {s t : Multiset α}
    (hp : p ∈ pairs A m) (_hs : s ∈ V k)
    (hq : q ∈ pairs A m') (ht : t ∈ V k')
    (e : p.toMultiset + s = q.toMultiset + t) :
    p = q ∧ s = t := by
  induction p using Sym2.inductionOn with
  | _ x y =>
    induction q using Sym2.inductionOn with
    | _ z w =>
      obtain ⟨i,_,hx,hy⟩ := (mem_pairs A m x y).mp hp
      obtain ⟨j,_,hz,hw⟩ := (mem_pairs A m' z w).mp hq
      rw [pair_add,pair_add] at e
      have hx' : x ∈ z ::ₘ w ::ₘ t := e ▸ Multiset.mem_cons_self x _
      simp only [Multiset.mem_cons] at hx'
      rcases hx' with rfl | rfl | hbad
      · have he : y ::ₘ s = w ::ₘ t := by simpa using e
        have hy' : y ∈ w ::ₘ t := he ▸ Multiset.mem_cons_self y s
        have h := (Multiset.mem_cons.mp hy').resolve_right (avoid _ _ _ _ hy ht)
        subst w
        exact ⟨rfl,by simpa using he⟩
      · rw [Multiset.cons_swap z x] at e
        have he : y ::ₘ s = z ::ₘ t := by simpa using e
        have hy' : y ∈ z ::ₘ t := he ▸ Multiset.mem_cons_self y s
        have h := (Multiset.mem_cons.mp hy').resolve_right (avoid _ _ _ _ hy ht)
        subst z
        exact ⟨Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩),by simpa using he⟩
      · exact (avoid _ _ _ _ hx ht hbad).elim

end Walsh.Code
