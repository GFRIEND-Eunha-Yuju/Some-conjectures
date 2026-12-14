import Q474.Decision.TraceBox
import Q474.Decision.PowerTarget

namespace Q474.Decision.FieldCode

def candidates (basis : List Code) (D B : ℕ) : List Code :=
  (box B basis.length).map fun js => binary 5 (linearCode B basis js) (natCode D)

def boxSearch (rel q : List Rational.Code) (basis : List Code) (d D B : ℕ) : Bool :=
  (candidates basis D B).any (Rational.checkPower rel q d)

set_option maxHeartbeats 1000000 in
theorem candidates_primrec :
    Primrec₂ (fun (basis : List Code) (t : ℕ × ℕ) => candidates basis t.1 t.2) := by
  have hb : Primrec (fun z : List Code × ℕ × ℕ => z.2.2) := Primrec.snd.comp Primrec.snd
  have hd : Primrec (fun z : List Code × ℕ × ℕ => natCode z.2.1) :=
    natCode_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hs : Primrec₂ (fun (z : List Code × ℕ × ℕ) (js : List ℕ) =>
      binary 5 (linearCode z.2.2 z.1 js) (natCode z.2.1)) :=
    Primrec₂.mk ((binary_primrec 5).comp
      (linearCode_primrec.comp ((hb.pair Primrec.fst).comp Primrec.fst) Primrec.snd)
      (hd.comp Primrec.fst))
  have hl : Primrec (fun z : List Code × ℕ × ℕ => box z.2.2 z.1.length) :=
    box_primrec.comp hb (Primrec.list_length.comp Primrec.fst)
  unfold candidates
  exact Primrec₂.mk (Primrec.list_map hl hs)

theorem any_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → α → Bool} (hp : Primrec₂ p) :
    Primrec₂ (fun (b : β) (l : List α) => l.any (p b)) := by
  have hs : Primrec₂ (fun (z : β × List α) (t : α × Bool) => p z.1 t.1 || t.2) :=
    Primrec₂.mk (Primrec.or.comp
      (hp.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  refine Primrec₂.mk ((Primrec.list_foldr Primrec.snd (Primrec.const false) hs).of_eq ?_)
  rintro ⟨b, l⟩
  induction l <;> simp [*]

set_option maxHeartbeats 1000000 in
theorem boxSearch_primrec :
    Primrec (fun z : List Rational.Code × List Rational.Code × List Code × ℕ × ℕ × ℕ =>
      boxSearch z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  have ht : Primrec (fun z : List Rational.Code × List Rational.Code × List Code × ℕ × ℕ × ℕ =>
      z.2.2) := Primrec.snd.comp Primrec.snd
  have hp := Primrec.snd.comp ht
  exact (any_primrec Rational.checkPower_primrec).comp
    (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp hp)))
    (candidates_primrec.comp (Primrec.fst.comp ht) (Primrec.snd.comp hp))

theorem boxSearch_iff {K : Type*} [Field K] [CharZero K] {a : K} {rel : List Rational.Code}
    {basis : List Code} {values : List K} (hr : Rational.Relation a rel)
    (hb : List.Forall₂ (Represents a) basis values) (q : List Rational.Code) (d D B : ℕ) :
    boxSearch rel q basis d D B = true ↔
      ∃ js ∈ box B basis.length,
        (((values.zip js).map (fun t => ((t.2 : K) - (B : K)) * t.1)).sum / (D : K)) ^ d =
          Rational.eval a q := by
  rw [boxSearch, List.any_eq_true, candidates]
  constructor
  · rintro ⟨p, hp, ht⟩
    obtain ⟨js, hjs, rfl⟩ := List.mem_map.mp hp
    exact ⟨js, hjs, (Rational.checkPower_iff hr q d
      ((linearCode_represents hb B js).div (natCode_represents a D))).mp ht⟩
  · rintro ⟨js, hjs, ht⟩
    refine ⟨_, List.mem_map.mpr ⟨js, hjs, rfl⟩, ?_⟩
    exact (Rational.checkPower_iff hr q d
      ((linearCode_represents hb B js).div (natCode_represents a D))).mpr ht

end Q474.Decision.FieldCode
