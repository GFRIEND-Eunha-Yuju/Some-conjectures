import CodeInsertion
import CodeTotal
open Finset
namespace Walsh.Code
open scoped Classical
noncomputable section

abbrev Lab := Σ k : ℕ, ↥((layer k).full k)
abbrev Labelling := ∀ h k : ℕ, ↥(root (layer h).low k) ↪ ↥((layer k).full k)

private theorem small_card (h k : ℕ) :
    ((root (layer h).low k).card : ℝ) = rLe k h := low_card h k

def relabel : Labelling := fun h k =>
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,Fintype.card_coe]
    have hle : ((root (layer h).low k).card : ℝ) ≤ ((layer k).full k).card := by
      rw [small_card, full_card, rLe_eq_r k k (by omega)]
      exact rLe_le_r k h
    exact_mod_cast hle))

def MatchLabel (f : Labelling) (h : ℕ) (x : Multiset (layer h).α) (t : Lab) : Prop :=
  ∃ (k m : ℕ) (s : ↥(root (layer h).low k)) (p : Sym2 (layer h).α),
    p ∈ bicentric h m ∧ p.toMultiset + s.val = x ∧ (⟨k,f h k s⟩ : Lab) = t

def recoverWith (f : Labelling) : (Σ h, CentralType h) → Option Lab
  | ⟨0,_⟩ => none
  | ⟨h+1,x⟩ =>
    if e : ∃ t, MatchLabel f h x t then some (Classical.choose e) else none

def recover := recoverWith relabel

theorem recoverWith_event (f : Labelling) (t : Lab) (h : ℕ) (hk : t.1 ≤ h) (m : ℕ) :
    ∃ s ∈ root (layer h).low t.1, ∀ p ∈ bicentric h m,
      recoverWith f ⟨h+1,p.toMultiset+s⟩ = some t := by
  obtain ⟨k,y⟩ := t
  change k ≤ h at hk
  have heq : Fintype.card ↥(root (layer h).low k) = Fintype.card ↥((layer k).full k) := by
    rw [Fintype.card_coe,Fintype.card_coe]
    have he : ((root (layer h).low k).card : ℝ) = ((layer k).full k).card := by
      rw [small_card,full_card,rLe_eq_r k k (by omega),rLe_eq_r k h (by omega)]
    exact_mod_cast he
  have sur := (Fintype.bijective_iff_injective_and_card (f h k)).mpr
    ⟨(f h k).injective,heq⟩
  obtain ⟨s,hs⟩ := sur.2 y
  refine ⟨s.val,s.property,?_⟩
  intro p hp
  have dv := root_mem (layer h).w (layer h).low (layer h).P (layer h).pos (layer h).memLow
  have avoid : ∀ i j x v, x ∈ exactHeight h i → v ∈ root (layer h).low j → x ∉ v := by
    intro i j x v hx hv hxv
    exact ((exact_mem h i x).mp hx).2 (((dv j v).mp hv).2 x hxv)
  have has : ∃ t, MatchLabel f h (p.toMultiset + s.val) t :=
    ⟨_, k, m, s, p, hp, rfl, rfl⟩
  change (if e : ∃ t, MatchLabel f h (p.toMultiset + s.val) t then some (Classical.choose e) else none) = _
  rw [dite_eq_left has]
  congr 1
  obtain ⟨k',m',s',q,hq,eq,lab⟩ := Classical.choose_spec has
  have es := (insertion_injective avoid hq s'.property hp s.property eq).2
  have e1 := ((dv k' s'.val).mp s'.property).1
  have e2 := ((dv k s.val).mp s.property).1
  rw [es] at e1
  have ek := e1.symm.trans e2
  clear e1
  subst k'
  have es' : s' = s := Subtype.ext es
  rw [← lab,es',hs]

theorem recover_event (t : Lab) (h : ℕ) (hk : t.1 ≤ h) (m : ℕ) :
    ∃ s ∈ root (layer h).low t.1, ∀ p ∈ bicentric h m,
      recover ⟨h+1,p.toMultiset+s⟩ = some t :=
  recoverWith_event relabel t h hk m

end
end Walsh.Code
