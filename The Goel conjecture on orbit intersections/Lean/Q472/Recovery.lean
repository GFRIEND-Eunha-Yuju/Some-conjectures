import Q472.Decision.Group

namespace Q472.Recovery

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
private theorem encoded (x y : ℕ → X) (h : ∃ n m, x n = y m) :
    ∃ k : ℕ, x (Nat.unpair k).1 = y (Nat.unpair k).2 := by
  obtain ⟨n,m,he⟩ := h
  refine ⟨Nat.pair n m, ?_⟩
  rw [Nat.unpair_pair]
  exact he

def recover (x y : ℕ → X) (decision : Bool)
    (correct : decision = true ↔ ∃ n m, x n = y m) : Option (ℕ × ℕ) :=
  if h : decision = true then
    some (Nat.unpair (Nat.find (encoded x y (correct.mp h))))
  else none

theorem recover_spec (x y : ℕ → X) (decision : Bool)
    (correct : decision = true ↔ ∃ n m, x n = y m) :
    match recover x y decision correct with
    | none => ∀ n m, x n ≠ y m
    | some t => x t.1 = y t.2 := by
  unfold recover
  by_cases h : decision = true
  · rw [dite_eq_left h]
    exact Nat.find_spec (encoded x y (correct.mp h))
  · rw [dite_eq_right h]
    exact fun n m he => h (correct.mpr ⟨n,m,he⟩)

end Q472.Recovery

