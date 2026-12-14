import Q474.Decision.RawQuotient
import Q474.Decision.ComputablePromise

namespace Q474.Decision.FieldCode

open NumberField IsDedekindDomain

abbrev QuotientReportInput := QuotientInput × ℕ × ℕ

noncomputable def quotientReport : QuotientReportInput → Part PeriodicCode :=
  partialTabulateCode (fun u => Part.some u.2.1) (fun u => Part.some u.2.2)
    (fun u => quotientHit u.1)

theorem quotientReport_partrec : Partrec quotientReport := by
  have hc : Computable (fun u : QuotientReportInput => u.2.1) :=
    Computable.fst.comp Computable.snd
  have hp : Computable (fun u : QuotientReportInput => u.2.2) :=
    Computable.snd.comp Computable.snd
  have ht : Partrec₂ (fun u : QuotientReportInput => quotientHit u.1) :=
    quotientHit_partrec.comp (Computable.fst.comp Computable.fst) Computable.snd
  exact partialTabulateCode_partrec hc.partrec hp.partrec ht

variable {K : Type*} [Field K] [NumberField K]

def quotientTruth (S : Set (HeightOneSpectrum (𝓞 K))) (F G : List (List K × K)) (n : ℕ) :=
  seriesValue G n ≠ 0 ∧ seriesValue F n / seriesValue G n ∈ S.integer K

theorem quotientReport_correct {a : K} {z : 𝓞 K} {u : QuotientInput}
    {S : Set (HeightOneSpectrum (𝓞 K))} {F G : List (List K × K)}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1)
    (hz : Represents a u.2.1 (z : K)) (hs : placeSupport z = S)
    (hf : SeriesRepresents a u.2.2.1 F) (hg : SeriesRepresents a u.2.2.2 G)
    {c p : ℕ} (hp : 0 < p)
    (step : ∀ n, c ≤ n → (quotientTruth S F G (n + p) ↔ quotientTruth S F G n)) :
    ∃ t, quotientReport (u, c, p) = Part.some t ∧
      t.1 = c ∧ t.2.1 = p ∧ ∀ n, codeMem t n ↔ quotientTruth S F G n := by
  subst S
  choose truth ht he using quotientHit_correct hgen ha hr hz hf hg
  have hstep : ∀ n, c ≤ n → truth (n + p) = truth n := by
    intro n hn
    exact Bool.eq_iff_iff.mpr ((he _).trans ((step n hn).trans (he n).symm))
  refine ⟨tabulateCode c p truth, ?_, rfl, rfl, fun n =>
    (tabulateCode_correct hp hstep n).trans (he n)⟩
  unfold quotientReport
  exact partialTabulateCode_eq (truth := truth) (c := c) (p := p)
    rfl rfl (fun i _ => ht i) (fun r _ => ht _)

end Q474.Decision.FieldCode
