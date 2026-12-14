module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldOperations
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TupleTransfer

/-! Transfer the two sums in the normalized zero-sum height estimate. -/

@[expose] public section
noncomputable section

namespace Q472Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.Transcendence

def totalHeight {K : Type} [Field K] [NumberField K] (xs : List K) : ℝ :=
  (xs.map Arith.height).sum

def totalHit {K : Type} [Field K] [NumberField K] (xs : List K) : ℝ :=
  (xs.map fun x => Transfer.RealWorld.mean (Transfer.RealWorld.hit x)).sum

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]

def iTotalHeight (l : M.ty F.list) : M.R :=
  M.fn (F.list ⟶ₛ .real) (tag% "Q472.TotalHeight") (fun c => totalHeight (K := F c)) l

def iTotalHit (l : M.ty F.list) : M.R :=
  M.fn (F.list ⟶ₛ .real) (tag% "Q472.TotalHit") (fun c => totalHit (K := F c)) l

/-- A single event works for all standard lengths, with multiplicities retained. -/
def totals : Event fun M : ManySortedModel C => ∀ xs : List (M.ty F),
    iTotalHeight M F (M.list xs) = (xs.map M.height).sum ∧
    iTotalHit M F (M.list xs) = (xs.map fun x => M.mean (M.hit x)).sum := by
  at_generic M =>
    intro xs
    induction xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil, list_nil]
      transfer
      exact fun _ => ⟨rfl, rfl⟩
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, list_cons]
      rw [← ih.1, ← ih.2]
      transfer
      exact fun _ _ _ => ⟨List.sum_cons, List.sum_cons⟩

end Q472Search
