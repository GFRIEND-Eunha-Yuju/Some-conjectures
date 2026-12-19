import Mathlib

namespace Q478

/-- The search runs for a specified amount of fuel, independently of the proof
of termination. A left result is a finished enumeration. -/
def runSearch {State Answer : Type*} (step : State → Answer ⊕ State) :
    ℕ → State → Option Answer
  | 0, _ => none
  | n+1, s => match step s with
    | .inl a => some a
    | .inr t => runSearch step n t

theorem search_correct {State Answer : Type*} (step : State → Answer ⊕ State)
    (lt : State → State → Prop) (wf : WellFounded lt)
    (valid : State → Prop) (correct : Answer → Prop)
    (finish : ∀ s a, valid s → step s = .inl a → correct a)
    (move : ∀ s t, valid s → step s = .inr t → valid t ∧ lt t s)
    (start : State) (h : valid start) :
    ∃ n a, correct a ∧ ∀ m ≥ n, runSearch step m start = some a := by
  induction start using wf.induction with
  | h s ih =>
    cases e : step s with
    | inl a =>
      refine ⟨1, a, finish s a h e, ?_⟩
      rintro (_ | m) hm
      · omega
      · simp [runSearch, e]
    | inr t =>
      obtain ⟨ht, hs⟩ := move s t h e
      obtain ⟨n, a, ha, hn⟩ := ih t hs ht
      refine ⟨n+1, a, ha, ?_⟩
      rintro (_ | m) hm
      · omega
      · simpa [runSearch, e] using hn m (by omega)

end Q478

