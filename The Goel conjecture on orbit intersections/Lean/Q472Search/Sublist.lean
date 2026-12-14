module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TupleTransfer

/-!
# Nonvanishing of sums over external sublists

The three rules for `List.Sublist` suffice for every standard list length.
In particular, selecting occurrences does not require decidable equality.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

namespace Q472Search

universe u
variable {C : Type u}

def iSublist (M : ManySortedModel C) (F : Fam C) (ys xs : M.ty F.list) : Prop :=
  M.fn (F.list ⟶ₛ F.list ⟶ₛ .prop) (tag% "Q472.Sublist")
    (fun c (ys xs : List (F c)) => ys.Sublist xs) ys xs

def sublist_list (F : Fam C) :
    Event fun M : ManySortedModel C => ∀ ys xs : List (M.ty F),
      ys.Sublist xs → iSublist M F (M.list ys) (M.list xs) := by
  at_generic M =>
    intro ys xs h
    induction h with
    | slnil =>
      rw [list_nil]
      transfer
      exact fun _ => List.Sublist.slnil
    | cons x _ ih =>
      rw [list_cons]
      revert ih
      transfer
      exact fun _ _ _ _ h => List.Sublist.cons _ h
    | cons_cons x _ ih =>
      rw [list_cons, list_cons]
      revert ih
      transfer
      exact fun _ _ _ _ h => List.Sublist.cons_cons _ h

def iNondegenerate (M : ManySortedModel C) (F : Fam C) [∀ c, Field (F c)]
    (l : M.ty F.list) : Prop :=
  M.fn (F.list ⟶ₛ .prop) (tag% "Q472.Nondegenerate")
    (fun c (xs : List (F c)) =>
      ∀ ys : List (F c), ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0) l

def nondegenerate (F : Fam C) [∀ c, Field (F c)] :
    Event fun M : ManySortedModel C => ∀ xs : List (M.ty F),
      iNondegenerate M F (M.list xs) →
      ∀ ys : List (M.ty F), ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0 := by
  at_generic M =>
    have apply_internal : ∀ xs ys : M.ty F.list,
        iNondegenerate M F xs → iSublist M F ys xs → ys ≠ M.lnil → M.lsum ys ≠ 0 := by
      transfer
      exact fun _ _ ys h hsub hne => h ys hsub hne
    intro xs hx ys hsub hne
    have hnil : M.list ys ≠ M.list ([] : List (M.ty F)) :=
      fun h => hne (here% (list_injective F) h)
    rw [list_nil] at hnil
    rw [← here% (sum_list F)]
    exact apply_internal _ _ hx (here% (sublist_list F) ys xs hsub) hnil

end Q472Search
