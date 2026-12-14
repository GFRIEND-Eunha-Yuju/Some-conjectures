import Mathlib.Computability.Primrec.List

namespace Q474.Decision

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem list_all_primrec₂ {p : β → α → Bool} (hp : Primrec₂ p) :
    Primrec₂ (fun (b : β) (l : List α) => l.all (p b)) := by
  have hs : Primrec₂ (fun (z : β × List α) (t : α × Bool) => p z.1 t.1 && t.2) :=
    Primrec₂.mk (Primrec.and.comp
      (hp.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  refine Primrec₂.mk ((Primrec.list_foldr Primrec.snd (Primrec.const true) hs).of_eq ?_)
  rintro ⟨b, l⟩
  induction l <;> simp [*]

theorem list_all_primrec {p : α → Bool} (hp : Primrec p) :
    Primrec (fun l : List α => l.all p) := by
  have h : Primrec₂ (fun (_ : ℕ) (a : α) => p a) := Primrec₂.mk (hp.comp Primrec.snd)
  exact (list_all_primrec₂ h).comp (Primrec.const 0) Primrec.id

end Q474.Decision
