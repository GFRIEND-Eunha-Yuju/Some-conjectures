import HamiltonAbsBase
import HamiltonAbsCoverBase

namespace Q404
open scoped Classical
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {E : α → α → Prop} {K : Finset (α × α)}
    {d : ℕ} {S : Finset α} {P : Finset (α × α × Finset α)}

omit [Fintype α] in
private theorem pick_pairs [Nonempty α] (hc : Cover E K d) (hp : P.card ≤ d) :
    ∃ f : α × α × Finset α → α × α, Set.InjOn f (↑P) ∧
      ∀ p ∈ P, f p ∈ K ∧ E (f p).1 p.1 ∧ E p.2.1 (f p).2 := by
  induction P using Finset.induction_on with
  | empty =>
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨fun _ => (a,a), by simp⟩
  | @insert p P hn ih =>
    rw [card_insert_of_notMem hn] at hp
    obtain ⟨f,hf,hg⟩ := ih (by omega)
    have lt : (P.image f).card < (K.filter (fun q => E q.1 p.1 ∧ E p.2.1 q.2)).card :=
      lt_of_le_of_lt card_image_le (lt_of_lt_of_le hp (hc.covers _ _))
    obtain ⟨q,hq,hq'⟩ := exists_mem_notMem_of_card_lt_card lt
    refine ⟨fun x => if x = p then q else f x, ?_, ?_⟩
    · intro x hx y hy hxy
      change x ∈ insert p P at hx
      change y ∈ insert p P at hy
      dsimp only at hxy
      split_ifs at hxy with h1 h2 h3
      · exact h1.trans h2.symm
      · exact False.elim (hq' (mem_image.mpr ⟨y,(mem_insert.mp hy).resolve_left h2,hxy.symm⟩))
      · exact False.elim (hq' (mem_image.mpr ⟨x,(mem_insert.mp hx).resolve_left h1,hxy⟩))
      · exact hf ((mem_insert.mp hx).resolve_left h1) ((mem_insert.mp hy).resolve_left h3) hxy
    · intro x hx
      by_cases h : x = p
      · subst x
        simpa using mem_filter.mp hq
      · simpa [h] using hg x ((mem_insert.mp hx).resolve_left h)

theorem assign_cover (hc : Cover E K d) (hp : P.card ≤ d)
    (hch : ∀ p ∈ P, Chain E p.1 p.2.1 p.2.2)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p.2.2 q.2.2)
    (hu : P.biUnion (fun p => p.2.2) = Sᶜ) :
    ∃ F : α × α → Finset α, K.biUnion F = Sᶜ ∧
      (∀ p ∈ K, ∀ q ∈ K, p ≠ q → Disjoint (F p) (F q)) ∧
      (∀ p ∈ K, F p = ∅ ∨ ∃ a b, Chain E a b (F p) ∧ E p.1 a ∧ E b p.2) := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    refine ⟨fun _ => ∅, ?_, by simp, by simp⟩
    ext a
    exact isEmptyElim a
  | inr h =>
    obtain ⟨f,hf,hg⟩ := pick_pairs hc hp
    let F := fun q => (P.filter fun p => f p = q).biUnion fun p => p.2.2
    have mem (x : α) (q : α × α) : x ∈ F q ↔ ∃ p ∈ P, f p = q ∧ x ∈ p.2.2 := by
      simp only [F,mem_biUnion,mem_filter,and_assoc]
    refine ⟨F,?_,?_,?_⟩
    · rw [← hu]
      ext x
      simp only [mem_biUnion,mem]
      exact ⟨fun ⟨_,_,p,hp',_,hx⟩ => ⟨p,hp',hx⟩,
        fun ⟨p,hp',hx⟩ => ⟨f p,(hg p hp').1,p,hp',rfl,hx⟩⟩
    · intro p _ q _ hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,ei,hxi⟩ := (mem x p).mp hx
      obtain ⟨j,hj,ej,hxj⟩ := (mem x q).mp hy
      exact Finset.disjoint_left.mp (hd i hi j hj (fun e => hne (ei.symm.trans
        ((congrArg f e).trans ej)))) hxi hxj
    · intro q _
      by_cases hex : ∃ p ∈ P, f p = q
      · obtain ⟨p,hp',rfl⟩ := hex
        have eq : F (f p) = p.2.2 := by
          ext x
          rw [mem]
          constructor
          · rintro ⟨i,hi,e,hx⟩
            rwa [← hf hi hp' e]
          · exact fun hx => ⟨p,hp',rfl,hx⟩
        rw [eq]
        exact Or.inr ⟨_,_,hch p hp',(hg p hp').2⟩
      · left
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨p,hp',e,_⟩ := (mem x q).mp hx
        exact hex ⟨p,hp',e⟩
end Q404


