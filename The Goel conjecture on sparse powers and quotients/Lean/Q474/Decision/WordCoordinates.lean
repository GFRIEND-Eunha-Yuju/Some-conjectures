import Q474.Decision.WordCover

namespace Q474.Decision.FieldCode

def rowFor (u : RelationInput) (p : Code) : List ℕ :=
  (box u.2.1 u.2.2.length).foldr
    (fun j acc => bif matchesWord (u, p) j then j else acc) []

theorem rowFor_primrec : Primrec₂ rowFor := by
  have hr : Primrec₂ (fun (z : RelationInput × Code) (t : List ℕ × List ℕ) =>
      bif matchesWord z t.1 then t.1 else t.2) :=
    Primrec₂.mk (Primrec.cond (matchesWord_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have hb : Primrec (fun u : RelationInput × Code => box u.1.2.1 u.1.2.2.length) :=
    box_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact Primrec₂.mk (Primrec.list_foldr hb (Primrec.const []) hr)

theorem rowFor_matches (u : RelationInput) (p : Code)
    (h : (box u.2.1 u.2.2.length).any (matchesWord (u, p)) = true) :
    rowFor u p ∈ box u.2.1 u.2.2.length ∧ matchesWord (u, p) (rowFor u p) = true := by
  unfold rowFor
  generalize box u.2.1 u.2.2.length = l at *
  induction l with
  | nil => simp at h
  | cons j l ih =>
    cases hj : matchesWord (u, p) j with
    | true => simp [hj]
    | false =>
      simp only [List.any_cons, hj, Bool.false_or] at h
      simpa only [List.foldr_cons, hj, Bool.cond_false] using
        And.intro (List.mem_cons_of_mem j (ih h).1) (ih h).2

def coordinateRows (u : RelationInput) (ps : List Code) : List (List ℕ) :=
  ps.map (rowFor u)

theorem coordinateRows_primrec : Primrec₂ coordinateRows := by
  have h : Primrec₂ (fun (z : RelationInput × List Code) (p : Code) => rowFor z.1 p) :=
    Primrec₂.mk (rowFor_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec₂.mk (Primrec.list_map Primrec.snd h)

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {ps qs : List Code} {n : ℕ}

def RowRepresents (x : Fin n → Kˣ) (B : ℕ) (r : List ℕ) (y : K) : Prop :=
  ∃ j : Fin n → ℕ, r = List.ofFn j ∧ (∀ i, j i ≤ 2 * B) ∧
    ((groupWord x (decodedRow B j) : Kˣ) : K) = y

theorem rowFor_correct (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    {p : Code} {y : K} (hp : Represents a p y) (B : ℕ)
    (h : (box B ps.length).any (matchesWord ((rel, B, ps), p)) = true) :
    RowRepresents x B (rowFor (rel, B, ps) p) y := by
  obtain ⟨hm, he⟩ := rowFor_matches (rel, B, ps) p h
  obtain ⟨hl, hbound⟩ := (mem_box _).mp hm
  have hl' : ps.length = n := by simpa using hx.length_eq
  obtain ⟨j, hj⟩ := list_ofFn_length _ (hl.trans hl')
  rw [hj] at hbound he
  refine ⟨j, hj, fun i => hbound _ ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩), ?_⟩
  simp only [matchesWord, wordCode] at he
  have ht := (Rational.codeEqual_iff hr (wordCode_aux x j B hx (one a)) hp).mp he
  rw [one_mul] at ht
  exact ht

theorem coordinateRows_correct (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    {ys : List K} (hy : List.Forall₂ (Represents a) qs ys) (B : ℕ)
    (h : coversWords (rel, B, ps) qs = true) :
    List.Forall₂ (RowRepresents x B) (coordinateRows (rel, B, ps) qs) ys := by
  induction hy with
  | nil => exact .nil
  | cons hp _ ih =>
    rw [coversWords, List.all_cons, Bool.and_eq_true] at h
    exact .cons (rowFor_correct hr x hx hp B h.1) (ih h.2)

end Q474.Decision.FieldCode
