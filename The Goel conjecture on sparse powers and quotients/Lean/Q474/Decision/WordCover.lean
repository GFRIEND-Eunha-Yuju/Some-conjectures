import Q474.Decision.Independent
import Q474.Decision.RootCodes
import Q474.Decision.Coverage

namespace Q474.Decision.FieldCode

def matchesWord (z : RelationInput × Code) (j : List ℕ) : Bool :=
  Rational.codeEqual z.1.1 (wordCode z.1.2.1 z.1.2.2 j) z.2

def coversWords (u : RelationInput) (ys : List Code) : Bool :=
  ys.all fun p => (box u.2.1 u.2.2.length).any (matchesWord (u, p))

theorem matchesWord_primrec : Primrec₂ matchesWord := by
  have hu : Primrec (fun z : (RelationInput × Code) × List ℕ => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hw := wordCode_primrec.comp (Primrec.snd.comp hu) Primrec.snd
  have he := Rational.codeEqual_primrec.comp (Primrec.fst.comp hu)
    (hw.pair (Primrec.snd.comp Primrec.fst))
  exact Primrec₂.mk (he.of_eq fun _ => rfl)

theorem coversWords_primrec : Primrec₂ coversWords := by
  have hb : Primrec (fun u : RelationInput => box u.2.1 u.2.2.length) :=
    box_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
  have h : Primrec₂ (fun (u : RelationInput) (p : Code) =>
      (box u.2.1 u.2.2.length).any (matchesWord (u, p))) :=
    Primrec₂.mk ((any_primrec matchesWord_primrec).comp Primrec.id (hb.comp Primrec.fst))
  exact list_all_primrec₂ h

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {ps qs : List Code} {n : ℕ}

theorem matchesWord_iff (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    {p : Code} {y : K} (hp : Represents a p y) (B : ℕ) :
    (box B ps.length).any (matchesWord ((rel, B, ps), p)) = true ↔
      ∃ u : Fin n → ℤ, (∀ i, (u i).natAbs ≤ B) ∧ ((groupWord x u : Kˣ) : K) = y := by
  have hl : ps.length = n := by simpa using hx.length_eq
  have ht (j : Fin n → ℕ) : matchesWord ((rel, B, ps), p) (List.ofFn j) = true ↔
      ((groupWord x (decodedRow B j) : Kˣ) : K) = y := by
    simp only [matchesWord, wordCode]
    rw [Rational.codeEqual_iff hr (wordCode_aux x j B hx (one a)) hp, one_mul]
    rfl
  rw [List.any_eq_true, hl]
  constructor
  · rintro ⟨l, hm, he⟩
    obtain ⟨h, hbound⟩ := (mem_box l).mp hm
    obtain ⟨j, rfl⟩ := list_ofFn_length l h
    refine ⟨decodedRow B j, ?_, (ht j).mp he⟩
    intro i
    have := hbound (j i) ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩)
    change ((j i : ℤ) - B).natAbs ≤ B
    omega
  · rintro ⟨u, hu, he⟩
    let j := fun i => digit B (u i)
    have hdec : decodedRow B j = u := by
      funext i
      have := hu i
      change (digit B (u i) : ℤ) - B = u i
      unfold digit
      omega
    refine ⟨List.ofFn j, (mem_box _).mpr ⟨List.length_ofFn, ?_⟩,
      (ht j).mpr (by rw [hdec, he])⟩
    intro k hk
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hk
    exact digit_le (hu i)

theorem coversWords_iff (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    {ys : List K} (hy : List.Forall₂ (Represents a) qs ys) (B : ℕ) :
    coversWords (rel, B, ps) qs = true ↔
      ∀ y ∈ ys, ∃ u : Fin n → ℤ, (∀ i, (u i).natAbs ≤ B) ∧ ((groupWord x u : Kˣ) : K) = y := by
  induction hy with
  | nil => simp [coversWords]
  | @cons p y l vs hp _ ih =>
    rw [coversWords, List.all_cons, Bool.and_eq_true]
    exact ((matchesWord_iff hr x hx hp B).and ih).trans (by simp)

def polyPrograms (qs : CoordinateRows) := qs.map polynomialCode

theorem polyPrograms_primrec : Primrec polyPrograms := by
  have h : Primrec₂ (fun (_ : CoordinateRows) (q : List Rational.Code) => polynomialCode q) :=
    Primrec₂.mk (polynomialCode_primrec.comp Primrec.snd)
  exact Primrec.list_map Primrec.id h

theorem polyPrograms_spec (a : K) (qs : CoordinateRows) :
    List.Forall₂ (Represents a) (polyPrograms qs) (qs.map (Rational.eval a)) := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih => exact .cons (polynomialCode_correct a q) ih

theorem polyPrograms_cover (hr : Rational.Relation a rel) (rows : CoordinateRows) :
    Rational.coverOK rel (polyPrograms rows) rows = true := by
  simp only [Rational.coverOK, polyPrograms, List.all_eq_true, List.any_eq_true]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨q, hq, (Rational.rowOK_iff hr (polynomialCode_correct a q) q).mpr rfl⟩

theorem polyPrograms_exists (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) (ys : List K) :
    ∃ qs : CoordinateRows, qs.map (Rational.eval a) = ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨p, hp⟩ := coverage a hgen y
    obtain ⟨q, hq⟩ := Rational.rowOK_exists hr hgen hp
    obtain ⟨qs, hqs⟩ := ih
    exact ⟨q :: qs, by rw [List.map_cons, hqs, ← (Rational.rowOK_iff hr hp q).mp hq]⟩

end Q474.Decision.FieldCode
