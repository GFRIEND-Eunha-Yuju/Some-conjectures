import Q474.Decision.ExactOutput
import Q474.Decision.DualCodes

namespace Q474.Decision.FieldCode

/-- The defining relation determines the trace-dual basis. -/
def rawDetect (rel : List Rational.Code) (d : ℕ) (p : Code) : Bool :=
  detect rel (dualCodes rel) d p

theorem rawDetect_primrec :
    Primrec₂ (fun (z : List Rational.Code × ℕ) p => rawDetect z.1 z.2 p) := by
  have hr : Primrec (fun z : (List Rational.Code × ℕ) × Code => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun z : (List Rational.Code × ℕ) × Code => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have h := detect_comp hr (dualCodes_primrec.comp hr) hd Primrec.snd
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

/-- A finite input consisting of the relation, exponent, period, two lists of
scaled bounds and a list of terms. -/
abbrev RawPowerInput :=
  List Rational.Code × ℕ × ℕ × List ℕ × List ℕ × List (List Code × Code)

def rawReport (u : RawPowerInput) : ℕ × List ℕ × List ℕ :=
  exactReport (u.1, dualCodes u.1, u.2)

theorem rawReport_computable : Computable rawReport := by
  have hr : Primrec (fun u : RawPowerInput => u.1) := Primrec.fst
  exact exactReport_computable.comp
    (hr.pair ((dualCodes_primrec.comp hr).pair Primrec.snd)).to_comp

variable {K : Type*} [Field K] [NumberField K] {a : K} {rel : List Rational.Code}
  {d w : ℕ} {bs cs : List ℕ} {input : List (List Code × Code)} {terms : List (List K × K)}
  (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (ha : IsIntegral ℤ a)
  (hr : Rational.Relation a rel) (hd : 0 < d)

include hgen ha hr hd

theorem rawDetect_correct (p : Code) (y : K) (hy : Represents a p y) :
    rawDetect rel d p = true ↔ ∃ x : K, x ^ d = y :=
  detect_correct hgen ha hr (dualCodes_correct hr hgen) hd p y hy

variable (hw : 0 < w) (hi : SeriesRepresents a input terms)
  (hclasses : ∀ r, r < w →
    (∃ root : ℕ → K, Q474.Arithmetic.SimpleRepresentation root ∧
      ∀ m, root m ^ d = seriesValue terms (w * m + r)) ∨
    (∀ m, (∃ y : K, y ^ d = seriesValue terms (w * m + r)) →
      m < cutoff (bs.getD r 0) (cs.getD r 0) + 1))

include hw hi hclasses

theorem rawReport_correct (n : ℕ) :
    (n ∈ (rawReport (rel, d, w, bs, cs, input)).2.1 ∨
      ∃ r ∈ (rawReport (rel, d, w, bs, cs, input)).2.2, ∃ m : ℕ, n = r + w * m) ↔
    ∃ y : K, y ^ d = seriesValue terms n :=
  exactOutput_correct (b := fun r => bs.getD r 0) (c := fun r => cs.getD r 0)
    hgen ha hr (dualCodes_correct hr hgen) hd hw hi hclasses n

theorem rawReport_threshold {n : ℕ} (hn : (rawReport (rel, d, w, bs, cs, input)).1 < n) :
    (∃ y : K, y ^ d = seriesValue terms n) ↔
    ∃ r ∈ (rawReport (rel, d, w, bs, cs, input)).2.2, ∃ m : ℕ, n = r + w * m :=
  exactThreshold_correct (b := fun r => bs.getD r 0) (c := fun r => cs.getD r 0)
    hgen ha hr (dualCodes_correct hr hgen) hd hw hi hclasses hn

end Q474.Decision.FieldCode
