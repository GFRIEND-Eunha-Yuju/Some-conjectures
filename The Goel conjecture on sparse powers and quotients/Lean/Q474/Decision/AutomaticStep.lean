import Q474.Decision.MultiClass
import Q474.Decision.DualOutput
import Q474.Decision.TorsionStep

namespace Q474.Decision.FieldCode

open NumberField

def autoStep (rel : List Rational.Code) (d : ℕ) : ℕ := torsionStep rel.length d

theorem autoStep_primrec : Primrec₂ autoStep :=
  Primrec₂.mk (torsionStep_primrec.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)

variable {K : Type*} [Field K] [NumberField K] {a : K} {rel : List Rational.Code}

theorem autoStep_spec (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) {d : ℕ} (hd : 0 < d) :
    0 < autoStep rel d ∧ d ∣ autoStep rel d ∧
      (∀ x : Kˣ, IsOfFinOrder x → x ^ autoStep rel d = 1) ∧
      ∀ Γ : Subgroup Kˣ, IsMulTorsionFree (Arithmetic.rootPowerGroup Γ (autoStep rel d)) := by
  have hl := hr.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp hgen)
  rw [autoStep, hl]
  exact ⟨torsionStep_pos _ hd, dvd_torsionStep _ _, torsionStep_kills d,
    fun Γ => Arithmetic.rootPowerGroup_torsionFree Γ _ (torsionStep_kills d)⟩

/-- A quotient report with the step read from the field presentation. -/
abbrev SteppedInput := QuotientInput × List (List (List Code × Code)) × ℕ

def addStep (u : SteppedInput) : ClassInput :=
  (u.1, u.2.1, autoStep u.1.1 1, u.2.2)

theorem addStep_primrec : Primrec addStep := by
  have hw : Primrec (fun u : SteppedInput => autoStep u.1.1 1) :=
    autoStep_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)
  exact Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    (hw.pair (Primrec.snd.comp Primrec.snd)))

noncomputable def steppedReport (u : SteppedInput) : Part PeriodicCode :=
  classReport (addStep u)

theorem steppedReport_partrec : Partrec steppedReport :=
  classReport_partrec.comp addStep_primrec.to_comp

theorem steppedReport_correct {u : SteppedInput} {z : 𝓞 K}
    {F G : List (List K × K)} {Hs : List (List (List K × K))}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1.1)
    (hz : Represents a u.1.2.1 (z : K))
    (hf : SeriesRepresents a u.1.2.2.1 F) (hg : SeriesRepresents a u.1.2.2.2 G)
    (hi : List.Forall₂ (SeriesRepresents a) u.2.1 Hs)
    (h : ∀ r, r < autoStep u.1.1 1 →
      (∀ m, u.2.2 ≤ m → ¬ quotientTruth (placeSupport z) F G (autoStep u.1.1 1 * m + r)) ∨
      ∃ H ∈ Hs, (∀ t ∈ H, t.2 ∈ (placeSupport z).integer K) ∧
        ∀ m, u.2.2 ≤ m →
          (quotientTruth (placeSupport z) F G (autoStep u.1.1 1 * m + r) ↔
            seriesValue H m ∈ (placeSupport z).integer K)) :
    ∃ t, steppedReport u = Part.some t ∧ 0 < t.2.1 ∧
      ∀ n, codeMem t n ↔ quotientTruth (placeSupport z) F G n :=
  classReport_correct (u := addStep u) hgen ha hr hz hf hg hi
    (autoStep_spec hgen hr Nat.zero_lt_one).1 h

abbrev SteppedPower := List Rational.Code × ℕ × List ℕ × List ℕ × List (List Code × Code)

def steppedPowerReport (u : SteppedPower) : ℕ × List ℕ × List ℕ :=
  rawReport (u.1, u.2.1, autoStep u.1 u.2.1, u.2.2)

theorem steppedPowerReport_computable : Computable steppedPowerReport := by
  have hr : Primrec (fun u : SteppedPower => u.1) := Primrec.fst
  have hd : Primrec (fun u : SteppedPower => u.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun u : SteppedPower => u.2.2) := Primrec.snd.comp Primrec.snd
  exact rawReport_computable.comp (hr.pair (hd.pair ((autoStep_primrec.comp hr hd).pair ht))).to_comp

theorem steppedPowerReport_correct {d : ℕ} {bs cs : List ℕ}
    {input : List (List Code × Code)} {terms : List (List K × K)}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (hd : 0 < d) (hi : SeriesRepresents a input terms)
    (hclasses : ∀ r, r < autoStep rel d →
      (∃ root : ℕ → K, Q474.Arithmetic.SimpleRepresentation root ∧
        ∀ m, root m ^ d = seriesValue terms (autoStep rel d * m + r)) ∨
      (∀ m, (∃ y : K, y ^ d = seriesValue terms (autoStep rel d * m + r)) →
        m < cutoff (bs.getD r 0) (cs.getD r 0) + 1)) (n : ℕ) :
    (n ∈ (steppedPowerReport (rel, d, bs, cs, input)).2.1 ∨
      ∃ r ∈ (steppedPowerReport (rel, d, bs, cs, input)).2.2,
        ∃ m, n = r + autoStep rel d * m) ↔ ∃ y : K, y ^ d = seriesValue terms n :=
  rawReport_correct hgen ha hr hd (autoStep_spec hgen hr hd).1 hi hclasses n

end Q474.Decision.FieldCode
