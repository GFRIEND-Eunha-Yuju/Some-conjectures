import Q474.Decision.Normalize
import Q474.Decision.Synthetic
import Q474.Decision.TraceBudget

namespace Q474.Decision.FieldCode

/-- A relation, a generator of the support and the tested expression. -/
abbrev LocalInput := List Rational.Code × Code × Code

/-- Rational rows for the expression, the trace dual and the final power. -/
abbrev LocalRows := List Rational.Code × List (List Rational.Code) × List Rational.Code

def raised (u : LocalInput) (r : LocalRows) : Code :=
  power (binary 4 (power u.2.1 (Rational.commonDen r.1 ^ u.1.length)) u.2.2)
    (Rational.bundleDen r.2.1 ^ u.1.length)

theorem raised_primrec : Primrec₂ raised := by
  have hl : Primrec (fun z : LocalInput × LocalRows => z.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hD := Rational.pow_nat_primrec.comp
    (Rational.commonDen_primrec.comp (Primrec.fst.comp Primrec.snd)) hl
  have hB := Rational.pow_nat_primrec.comp
    (Rational.bundleDen_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) hl
  have ht : Primrec (fun z : LocalInput × LocalRows => z.1.2) := Primrec.snd.comp Primrec.fst
  have hz := power_primrec.comp (Primrec.fst.comp ht) hD
  have hy := (binary_primrec 4).comp hz (Primrec.snd.comp ht)
  exact Primrec₂.mk ((power_primrec.comp hy hB).of_eq fun _ => rfl)

def localOK (u : LocalInput) (r : LocalRows) : Bool :=
  Rational.rowOK u.1 u.2.2 r.1 &&
    Rational.coverOK u.1 (dualCodes u.1) r.2.1 &&
    Rational.rowOK u.1 (raised u r) r.2.2

theorem localOK_primrec : Primrec₂ localOK := by
  have hr : Primrec (fun z : LocalInput × LocalRows => z.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun z : LocalInput × LocalRows => z.2.2) := Primrec.snd.comp Primrec.snd
  have hp : Primrec (fun z : LocalInput × LocalRows => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ha := Rational.rowOK_primrec.comp (hr.pair hp) (Primrec.fst.comp Primrec.snd)
  have hb := Rational.coverOK_primrec.comp (hr.pair (dualCodes_primrec.comp hr))
    (Primrec.fst.comp ht)
  have hx : Primrec (fun z : LocalInput × LocalRows => raised z.1 z.2) :=
    raised_primrec.comp Primrec.fst Primrec.snd
  have hc := Rational.rowOK_primrec.comp (hr.pair hx) (Primrec.snd.comp ht)
  exact Primrec₂.mk ((Primrec.and.comp (Primrec.and.comp ha hb) hc).of_eq fun _ => rfl)

noncomputable def localRows (u : LocalInput) : Part LocalRows := findCode (localOK u)

theorem localRows_partrec : Partrec localRows := findCode_partrec localOK_primrec

variable {K : Type*} [Field K] [NumberField K] {a z x : K} {u : LocalInput}

theorem raised_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a u.1) (hz : Represents a u.2.1 z)
    (hx : Represents a u.2.2 x) (r : LocalRows) :
    Represents a (raised u r) ((z ^ (Rational.commonDen r.1 ^ Module.finrank ℚ K) * x) ^
      (Rational.bundleDen r.2.1 ^ Module.finrank ℚ K)) := by
  have hn := hr.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp hgen)
  rw [← hn]
  exact ((hz.pow _).mul hx).pow _

theorem localRows_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a u.1) (hz : Represents a u.2.1 z)
    (hx : Represents a u.2.2 x) :
    ∃ r, localRows u = Part.some r ∧ localOK u r = true := by
  apply findCode_spec
  obtain ⟨q, hq⟩ := Rational.rowOK_exists hr hgen hx
  obtain ⟨qs, hs⟩ := Rational.coverOK_exists hr hgen (dualCodes_values a u.1)
  obtain ⟨w, hw⟩ := Rational.rowOK_exists hr hgen
    (raised_correct hgen hr hz hx (q, qs, []))
  refine ⟨(q, qs, w), ?_⟩
  simp only [localOK, Bool.and_eq_true]
  exact ⟨⟨hq, hs⟩, hw⟩

end Q474.Decision.FieldCode
