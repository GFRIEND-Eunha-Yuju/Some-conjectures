import Q478.Forms
import Q478.FormsOrbitCode
import Q478.FormsPlacesCode
import Q478.FormsSearchCode

namespace Q478.Forms

theorem runPlaceCode_primrec : Primrec runPlaceCode := by
  have entry : Primrec (fun e : Bool × List Bool => e.1 && e.2.all id) :=
    Primrec.and.comp Primrec.fst (primrecAllRows (p := fun _ b => b)
      Primrec.snd Primrec₂.right)
  have row : Primrec (fun r : List (Bool × List Bool) =>
      r.any fun e => e.1 && e.2.all id) :=
    primrecAnyRows (p := fun _ (e : Bool × List Bool) => e.1 && e.2.all id) Primrec.id
      (entry.comp Primrec.snd).to₂
  exact primrecAllRows (p := fun _ (r : List (Bool × List Bool)) =>
    r.any fun e => e.1 && e.2.all id) Primrec.id (row.comp Primrec.snd).to₂

variable {A B : Type} [Primcodable A] [Primcodable B]

private theorem filterByCode (p : A → Bool) (hp : Primrec p) :
    Primrec (fun xs : List A => xs.filter p) := by
  let step := fun q : A × List A => bif p q.1 then q.1 :: q.2 else q.2
  have hs : Primrec step := Primrec.cond (hp.comp Primrec.fst)
    (Primrec.list_cons.comp Primrec.fst Primrec.snd) Primrec.snd
  have fold : Primrec (fun xs : List A => xs.foldr (fun a ys => step (a, ys)) []) :=
    Primrec.list_foldr (h := fun _ : List A => step) Primrec.id
      (Primrec.const []) (hs.comp Primrec.snd).to₂
  refine fold.of_eq fun xs => ?_
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldr_cons, ih]
    cases h : p a <;> simp [step, h]

/-- The input may be arbitrarily long. Each row holds its own local table.
The candidate code and the table together use the standard product encoding. -/
def readForms (xs : List (A × PlaceCode)) : List A :=
  (xs.filter fun r => runPlaceCode r.2).map Prod.fst

theorem readForms_primrec : Primrec (readForms (A := A)) := by
  exact Primrec.list_map (g := fun _ (r : A × PlaceCode) => r.1)
    (filterByCode _ (runPlaceCode_primrec.comp Primrec.snd))
    (Primrec.fst.comp Primrec.snd).to₂

variable {V G : Type} {F : A → Type} {W : ∀ a, F a → Type} [DecidableEq V]

/-- Uniform in the list of families. Arithmetic data production enters via
the code of the rows, and geometric classification via the orbit test and
the map from a family to the code of its class. -/
theorem integralForms_primrec (R : A → A → Prop) [DecidableRel R]
    (descend : A → B) (atlas : ∀ a, PlaceData V (F a) (W a) G)
    (S : List V) (chosen : ∀ a, F a)
    (hr : Primrec₂ (fun a b => decide (R a b)))
    (hd : Primrec descend)
    (hc : Primrec (fun a => (atlas a).encode S (chosen a))) :
    Primrec (fun xs => integralForms R xs descend atlas S chosen) := by
  have hp : Primrec (fun a => (atlas a).test S (chosen a)) :=
    (runPlaceCode_primrec.comp hc).of_eq fun a =>
      ((atlas a).test_eq_runPlaceCode S (chosen a)).symm
  exact Primrec.list_map (g := fun _ => descend)
    ((filterByCode _ hp).comp (orbitReps_primrec_of_test R hr))
    (hd.comp Primrec.snd).to₂

def encodeFormRows (R : A → A → Prop) [DecidableRel R]
    (descend : A → B) (atlas : ∀ a, PlaceData V (F a) (W a) G)
    (S : List V) (chosen : ∀ a, F a) (xs : List A) : List (B × PlaceCode) :=
  (orbitReps R xs).map fun a => (descend a, (atlas a).encode S (chosen a))

omit [Primcodable A] [Primcodable B] in
theorem readForms_encodeFormRows (R : A → A → Prop) [DecidableRel R]
    (descend : A → B) (atlas : ∀ a, PlaceData V (F a) (W a) G)
    (S : List V) (chosen : ∀ a, F a) (xs : List A) :
    readForms (encodeFormRows R descend atlas S chosen xs) =
      integralForms R xs descend atlas S chosen := by
  unfold readForms encodeFormRows integralForms
  induction orbitReps R xs with
  | nil => rfl
  | cons a ys ih =>
    have h := (atlas a).test_eq_runPlaceCode S (chosen a)
    cases ht : (atlas a).test S (chosen a) <;>
      simp [ht, ← h, ih]

theorem integralForms_computable_of_rows (R : A → A → Prop) [DecidableRel R]
    (descend : A → B) (atlas : ∀ a, PlaceData V (F a) (W a) G)
    (S : List V) (chosen : ∀ a, F a)
    (rows : Computable (encodeFormRows R descend atlas S chosen)) :
    Computable (fun xs => integralForms R xs descend atlas S chosen) :=
  (readForms_primrec.to_comp.comp rows).of_eq
    (readForms_encodeFormRows R descend atlas S chosen)

end Q478.Forms
