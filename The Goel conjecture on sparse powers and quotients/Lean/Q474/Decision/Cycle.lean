import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate

/-! Search a finite orbit up to its first repeated state. The cardinality
bound is used only in the proof. The search compares states for equality,
so the transition need not be invertible. -/

namespace Q474.Decision

variable {α : Type*} [Fintype α] (step : α → α) (initial : α)

private theorem boundedCollision :
    ∃ j : ℕ, j ≤ Fintype.card α ∧
      ∃ i : Fin j, step^[j] initial = step^[i.val] initial := by
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card α + 1) => step^[k.val] initial)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨b.val, Nat.le_of_lt_succ b.isLt, ⟨a.val, hlt⟩, h.symm⟩
  · exact ⟨a.val, Nat.le_of_lt_succ a.isLt, ⟨b.val, hgt⟩, h⟩

private theorem collisionExists :
    ∃ j : ℕ, ∃ i : Fin j, step^[j] initial = step^[i.val] initial := by
  obtain ⟨j, _, h⟩ := boundedCollision step initial
  exact ⟨j, h⟩

variable [DecidableEq α]

private def firstRepeat : ℕ := Nat.find (collisionExists step initial)

private theorem entryExists :
    ∃ i : ℕ, i < firstRepeat step initial ∧
      step^[firstRepeat step initial] initial = step^[i] initial := by
  obtain ⟨i, h⟩ := Nat.find_spec (collisionExists step initial)
  exact ⟨i.val, i.isLt, h⟩

/-- Return the index of the earlier occurrence and the positive distance
to the first repeated state. -/
def findCycle : ℕ × ℕ :=
  let cut := Nat.find (entryExists step initial)
  (cut, firstRepeat step initial - cut)

theorem findCycle_pos : 0 < (findCycle step initial).2 :=
  Nat.sub_pos_of_lt (Nat.find_spec (entryExists step initial)).1

private theorem endOfCycle :
    (findCycle step initial).1 + (findCycle step initial).2 = firstRepeat step initial := by
  change Nat.find (entryExists step initial) +
    (firstRepeat step initial - Nat.find (entryExists step initial)) = _
  rw [Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt (Nat.find_spec (entryExists step initial)).1)]

/-- A prefix and one period together use at most the number of states. -/
theorem findCycle_bound :
    (findCycle step initial).1 + (findCycle step initial).2 ≤ Fintype.card α := by
  obtain ⟨j, hj, h⟩ := boundedCollision step initial
  rw [endOfCycle]
  exact Nat.le_trans (Nat.find_min' (collisionExists step initial) h) hj

/-- Determinism propagates the computed collision to every later index. -/
theorem findCycle_spec (m : ℕ) (hm : (findCycle step initial).1 ≤ m) :
    step^[m + (findCycle step initial).2] initial = step^[m] initial := by
  have h : step^[(findCycle step initial).1 + (findCycle step initial).2] initial =
      step^[(findCycle step initial).1] initial := by
    rw [endOfCycle]
    exact (Nat.find_spec (entryExists step initial)).2
  have ht := congrArg (step^[m - (findCycle step initial).1]) h
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    ← Nat.add_assoc, Nat.sub_add_cancel hm] at ht
  exact ht

end Q474.Decision
