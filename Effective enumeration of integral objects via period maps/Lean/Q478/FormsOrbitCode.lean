import Q478.FormsOrbit
import Mathlib

namespace Q478.Forms

theorem primrecAnyRows {X Y : Type*} [Primcodable X] [Primcodable Y]
    {f : X → List Y} {p : X → Y → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun x => (f x).any (p x)) := by
  have fold : Primrec (fun x => (f x).foldr (fun y b => p x y || b) false) :=
    Primrec.list_foldr (h := fun x (q : Y × Bool) => p x q.1 || q.2) hf
      (Primrec.const false) (Primrec.or.comp
        (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine fold.of_eq fun x => ?_
  induction f x with
  | nil => rfl
  | cons y ys ih => rw [List.foldr_cons, ih, List.any_cons]

variable {A : Type*} [Primcodable A] (R : A → A → Prop) [DecidableRel R]

/-- Orbit removal on lists of arbitrary length, with a primitive recursive test. -/
theorem orbitReps_primrec_of_test
    (hr : Primrec₂ (fun x y => decide (R x y))) : Primrec (orbitReps R) := by
  let step := fun p : A × List A =>
    bif p.2.any (fun y => decide (R p.1 y)) then p.2 else p.1 :: p.2
  have test : Primrec (fun p : A × List A => p.2.any (fun y => decide (R p.1 y))) :=
    primrecAnyRows (p := fun p : A × List A => fun y => decide (R p.1 y))
      Primrec.snd (hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hs : Primrec step :=
    Primrec.cond test Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
  have fold : Primrec (fun xs : List A => xs.foldr (fun x ys => step (x, ys)) []) :=
    Primrec.list_foldr (h := fun _ : List A => step) Primrec.id
      (Primrec.const []) (hs.comp Primrec.snd).to₂
  refine fold.of_eq fun xs => ?_
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, ih]
    simp only [step, Bool.cond_eq_ite, orbitReps]

theorem orbitReps_primrec [Finite A] : Primrec (orbitReps R) := by
  apply orbitReps_primrec_of_test R
  exact (Primrec.dom_finite (fun p : A × A => decide (R p.1 p.2))).to₂

end Q478.Forms
