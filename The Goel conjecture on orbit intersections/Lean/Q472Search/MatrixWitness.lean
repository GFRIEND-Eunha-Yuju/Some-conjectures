import Q472Search.Total

namespace Q472.Dispatch
open Q472.Presentation

variable {d : ℕ} (c : MatInstance d)

/-- Search the original times after the decision. Equal initial vectors
give an immediate answer without any arithmetic preprocessing. -/
def matrixWitness : Option (ℕ × ℕ) :=
  if c.x = c.y then some (0,0)
  else Recovery.recover (fun n => (c.A ^ n).mulVec c.x)
    (fun m => (c.B ^ m).mulVec c.y) (matrixDecision c) (matrixDecision_iff c)

theorem matrixWitness_spec :
    match matrixWitness c with
    | none => ∀ n m : ℕ, ¬ c.Hit n m
    | some t => c.Hit t.1 t.2 := by
  unfold matrixWitness
  by_cases h : c.x = c.y
  · rw [if_pos h]
    simp [MatInstance.Hit, h]
  · rw [if_neg h]
    exact Recovery.recover_spec (fun n => (c.A ^ n).mulVec c.x)
      (fun m => (c.B ^ m).mulVec c.y) (matrixDecision c) (matrixDecision_iff c)

theorem matrixWitness_none :
    matrixWitness c = none ↔ ∀ n m : ℕ, ¬ c.Hit n m := by
  have h := matrixWitness_spec c
  cases he : matrixWitness c with
  | none =>
    rw [he] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some t =>
    rw [he] at h
    exact ⟨fun hx => by contradiction, fun hn => False.elim (hn _ _ h)⟩

end Q472.Dispatch

#print axioms Q472.Dispatch.matrixWitness_spec
#print axioms Q472.Dispatch.matrixWitness_none
