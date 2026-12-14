import Q474.Decision.LocalDecision
import Q474.Decision.IntegralGenerator

namespace Q474.Decision.FieldCode

open NumberField IsDedekindDomain

/-- A common presentation of the field, the support, and the two recurrences. -/
abbrev QuotientInput :=
  List Rational.Code × Code × List (List Code × Code) × List (List Code × Code)

def quotientArgs (u : QuotientInput) (n : ℕ) : LocalInput :=
  (u.1, u.2.1, binary 5 (evalSum u.2.2.1 n) (evalSum u.2.2.2 n))

def denominatorZero (u : QuotientInput) (n : ℕ) : Bool :=
  Rational.seriesZero u.1 u.2.2.2 n

theorem quotientArgs_primrec : Primrec₂ quotientArgs := by
  have ht : Primrec (fun z : QuotientInput × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have hf := evalSum_primrec.comp (Primrec.fst.comp (Primrec.snd.comp ht)) Primrec.snd
  have hg := evalSum_primrec.comp (Primrec.snd.comp (Primrec.snd.comp ht)) Primrec.snd
  have hr : Primrec (fun z : QuotientInput × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  exact Primrec₂.mk (hr.pair ((Primrec.fst.comp ht).pair ((binary_primrec 5).comp hf hg)))

theorem denominatorZero_primrec : Primrec₂ denominatorZero := by
  have ht : Primrec (fun z : QuotientInput × ℕ => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun z : QuotientInput × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have hg := evalSum_primrec.comp (Primrec.snd.comp ht) Primrec.snd
  have h := Rational.codeZero_primrec.comp hr hg
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

noncomputable def quotientHit (u : QuotientInput) (n : ℕ) : Part Bool :=
  (localDecision (quotientArgs u n)).map (fun b => bif denominatorZero u n then false else b)

theorem quotientHit_partrec : Partrec₂ quotientHit := by
  have ht : Computable₂ (fun (z : QuotientInput × ℕ) (b : Bool) =>
      bif denominatorZero z.1 z.2 then false else b) :=
    Computable₂.mk (Computable.cond
      (denominatorZero_primrec.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst)) (Computable.const false) Computable.snd)
  have hu : Computable (fun z : QuotientInput × ℕ => quotientArgs z.1 z.2) :=
    quotientArgs_primrec.to_comp.comp Computable.fst Computable.snd
  exact ((localDecision_partrec.comp hu).map ht).to₂

variable {K : Type*} [Field K] [NumberField K] {a : K} {z : 𝓞 K}
  {u : QuotientInput} {F G : List (List K × K)}

theorem quotientHit_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1)
    (hz : Represents a u.2.1 (z : K))
    (hf : SeriesRepresents a u.2.2.1 F) (hg : SeriesRepresents a u.2.2.2 G) (n : ℕ) :
    ∃ b, quotientHit u n = Part.some b ∧
    (b = true ↔ seriesValue G n ≠ 0 ∧ seriesValue F n / seriesValue G n ∈
      (placeSupport z).integer K) := by
  obtain ⟨b, hb, hi⟩ := localDecision_correct (u := quotientArgs u n) hgen ha hr hz
    ((evalSum_represents hf n).div (evalSum_represents hg n))
  have he : denominatorZero u n = true ↔ seriesValue G n = 0 := Rational.seriesZero_iff hr hg n
  refine ⟨bif denominatorZero u n then false else b, by rw [quotientHit, hb, Part.map_some], ?_⟩
  cases h : denominatorZero u n with
  | false =>
    have hn : seriesValue G n ≠ 0 := mt he.mpr (by simp [h])
    simpa [hn] using hi
  | true => simp [he.mp h]

theorem quotient_coverage (S : Set (HeightOneSpectrum (𝓞 K))) (hs : S.Finite)
    (F G : List (List K × K)) :
    ∃ (a : K) (z : 𝓞 K) (u : QuotientInput),
      IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ ∧ IsIntegral ℤ a ∧
      z ≠ 0 ∧ placeSupport z = S ∧ Rational.Relation a u.1 ∧
      Represents a u.2.1 (z : K) ∧ SeriesRepresents a u.2.2.1 F ∧
      SeriesRepresents a u.2.2.2 G := by
  obtain ⟨a, ha, hgen⟩ := exists_integral_generator K
  obtain ⟨z, hz, hS⟩ := exists_placeSupport S hs
  obtain ⟨rel, hr⟩ := Rational.relation_exists a (IsIntegral.of_finite ℚ a)
  obtain ⟨p, hp⟩ := coverage a hgen (z : K)
  obtain ⟨f, hf⟩ := series_coverage (coverage a hgen) F
  obtain ⟨g, hg⟩ := series_coverage (coverage a hgen) G
  exact ⟨a, z, (rel, p, f, g), hgen, ha, hz, hS, hr, hp, hf, hg⟩

end Q474.Decision.FieldCode
