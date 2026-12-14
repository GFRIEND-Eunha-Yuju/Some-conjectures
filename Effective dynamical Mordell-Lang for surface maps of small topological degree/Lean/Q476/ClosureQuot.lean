import Mathlib

namespace Q476.Algo.Closure

open Encodable

variable {α : Type*} [Encodable α]

/-- Each class is represented by the term with the smallest encoding. -/
structure Normal (r : α → α → Bool) (_hr : Equivalence (fun a b => r a b = true)) where
  term : α
  minimal : ∀ b : α, r term b = true → encode term ≤ encode b

variable {r : α → α → Bool} {hr : Equivalence (fun a b => r a b = true)}

def reprTerm (x : Normal r hr) : α := x.term

-- The decoder may return a term even outside the image of the encoder.
private abbrev validCode (rel : α → α → Bool) (a : α) (n : ℕ) : Prop :=
  encode ((Encodable.decode n).getD a) = n ∧ rel a ((Encodable.decode n).getD a) = true

private theorem validCode_encode {a b : α} (h : r a b = true) :
    validCode r a (encode b) := by
  unfold validCode
  rw [encodek]
  exact ⟨rfl, h⟩

private theorem exists_validCode (rel : α → α → Bool)
    (equiv : Equivalence (fun a b => rel a b = true)) (a : α) :
    ∃ n, validCode rel a n :=
  ⟨encode a, validCode_encode (equiv.refl a)⟩

/-- The search terminates by the time it reaches the input's own code. -/
def norm (r : α → α → Bool) (hr : Equivalence (fun a b => r a b = true))
    (a : α) : Normal r hr where
  term := (Encodable.decode (Nat.find (exists_validCode r hr a))).getD a
  minimal := by
    intro b h
    have valid := Nat.find_spec (exists_validCode r hr a)
    exact le_trans (le_of_eq valid.1)
      (Nat.find_min' (exists_validCode r hr a) (validCode_encode (hr.trans valid.2 h)))

theorem related_norm (r : α → α → Bool) (hr : Equivalence (fun a b => r a b = true))
    (a : α) : r a (reprTerm (norm r hr a)) = true :=
  (Nat.find_spec (exists_validCode r hr a)).2

private theorem eq_of_related (x y : Normal r hr) (h : r (reprTerm x) (reprTerm y) = true) :
    x = y := by
  have same : x.term = y.term :=
    encode_injective (le_antisymm (x.minimal y.term h) (y.minimal x.term (hr.symm h)))
  cases x
  cases y
  cases same
  rfl

@[simp] theorem norm_reprTerm (x : Normal r hr) : norm r hr (reprTerm x) = x :=
  eq_of_related _ _ (hr.symm (related_norm r hr (reprTerm x)))

theorem norm_eq (a b : α) : norm r hr a = norm r hr b ↔ r a b = true := by
  constructor
  · intro h
    have ha := related_norm r hr a
    rw [h] at ha
    exact hr.trans ha (hr.symm (related_norm r hr b))
  · intro h
    exact eq_of_related _ _ (hr.trans (hr.symm (related_norm r hr a))
      (hr.trans h (related_norm r hr b)))

instance : Encodable (Normal r hr) :=
  Encodable.ofLeftInverse reprTerm (norm r hr) norm_reprTerm

instance : DecidableEq (Normal r hr) :=
  Encodable.decidableEqOfEncodable _

end Q476.Algo.Closure
