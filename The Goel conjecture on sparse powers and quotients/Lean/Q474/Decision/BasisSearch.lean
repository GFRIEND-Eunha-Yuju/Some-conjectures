import Q474.Decision.WordBasis
import Q474.Decision.WordCover

namespace Q474.Decision.FieldCode

abbrev BasisData := ℕ × CoordinateRows

def validBasis (u : FamilyInput) (t : BasisData) : Bool :=
  coversWords (u.1, t.1, u.2) (polyPrograms t.2) &&
  coversWords (u.1, t.1, polyPrograms t.2) u.2 &&
  independentTest (u.1, polyPrograms t.2) t.2

theorem validBasis_primrec : Primrec₂ validBasis := by
  have hr : Primrec (fun z : FamilyInput × BasisData => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hx : Primrec (fun z : FamilyInput × BasisData => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have ht : Primrec (fun z : FamilyInput × BasisData => z.2) := Primrec.snd
  have hb := Primrec.fst.comp ht
  have hq := Primrec.snd.comp ht
  have hy := polyPrograms_primrec.comp hq
  have hf := coversWords_primrec.comp (hr.pair (hb.pair hx)) hy
  have hg := coversWords_primrec.comp (hr.pair (hb.pair hy)) hx
  have hi := independentTest_primrec.comp (hr.pair hy) hq
  exact Primrec₂.mk ((Primrec.and.comp (Primrec.and.comp hf hg) hi).of_eq fun _ => rfl)

noncomputable def basisSearch (u : FamilyInput) : Part BasisData := findCode (validBasis u)

theorem basisSearch_partrec : Partrec basisSearch := findCode_partrec validBasis_primrec

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {ps qs : List Code} {n k : ℕ}

theorem coversWords_units (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    (y : Fin k → Kˣ) (hy : List.Forall₂ (Represents a) qs (List.ofFn fun i => (y i : K)))
    (B : ℕ) :
    coversWords (rel, B, ps) qs = true ↔ WordsWithin x y B := by
  rw [coversWords_iff hr x hx hy]
  constructor
  · intro h i
    obtain ⟨u, hu, he⟩ := h (y i : K) ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩)
    exact ⟨u, hu, Units.ext he⟩
  · intro h z hz
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hz
    obtain ⟨u, hu, he⟩ := h i
    exact ⟨u, hu, by rw [he]⟩

theorem validBasis_iff (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    (t : BasisData) :
    validBasis (rel, ps) t = true ↔
      ∃ k : ℕ, ∃ y : Fin k → Kˣ, t.2.map (Rational.eval a) = List.ofFn (fun i => (y i : K)) ∧
        WordBasis x y t.1 := by
  simp only [validBasis, Bool.and_eq_true]
  have hy := polyPrograms_spec a t.2
  have hq := polyPrograms_cover hr t.2
  constructor
  · rintro ⟨⟨hf, hg⟩, hi⟩
    have hmem := (coversWords_iff hr x hx hy t.1).mp hf
    obtain ⟨f, he⟩ := list_ofFn_length (n := t.2.length) (t.2.map (Rational.eval a))
      (List.length_map _)
    have hn (i) : f i ≠ 0 := by
      obtain ⟨u, _, hu⟩ := hmem (f i) (by rw [he]; exact (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩)
      exact hu ▸ (groupWord x u).ne_zero
    let y := fun i => Units.mk0 (f i) (hn i)
    rw [he] at hy
    have hy' : List.Forall₂ (Represents a) (polyPrograms t.2) (List.ofFn fun i => (y i : K)) := hy
    exact ⟨_, y, he, (independentTest_iff hgen ha hr y hy' hq).mp hi,
      (coversWords_units hr x hx y hy' t.1).mp hf,
      (coversWords_units hr y hy' x hx t.1).mp hg⟩
  · rintro ⟨k, y, he, hi, hf, hg⟩
    rw [he] at hy
    exact ⟨⟨(coversWords_units hr x hx y hy t.1).mpr hf,
      (coversWords_units hr y hy x hx t.1).mpr hg⟩,
      (independentTest_iff hgen ha hr y hy hq).mpr hi⟩

theorem basisSearch_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    (ht : IsMulTorsionFree (Subgroup.closure (Set.range x))) :
    ∃ t, basisSearch (rel, ps) = Part.some t ∧
      ∃ k : ℕ, ∃ y : Fin k → Kˣ, t.2.map (Rational.eval a) = List.ofFn (fun i => (y i : K)) ∧
        WordBasis x y t.1 := by
  obtain ⟨k, y, B, hb⟩ := wordBasis_exists x ht
  obtain ⟨rows, hrows⟩ := polyPrograms_exists hgen hr (List.ofFn fun i => (y i : K))
  have hv := (validBasis_iff hgen ha hr x hx (B, rows)).mpr ⟨k, y, hrows, hb⟩
  obtain ⟨t, he, ht'⟩ := findCode_spec (p := validBasis (rel, ps)) ⟨(B, rows), hv⟩
  exact ⟨t, he, (validBasis_iff hgen ha hr x hx t).mp ht'⟩

end Q474.Decision.FieldCode
