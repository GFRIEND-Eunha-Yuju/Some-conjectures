import Q474.Decision.SeriesPeriod
import Q474.Decision.QuotientReport

namespace Q474.Decision.FieldCode

open NumberField

/-- Original input followed by a quotient series and a bound for denominator zeros. -/
abbrev IntegralInput := QuotientInput × List (List Code × Code) × ℕ

noncomputable def integralReport (u : IntegralInput) : Part PeriodicCode :=
  (seriesCut (u.1.1, u.2.1)).bind fun N =>
    quotientReport (u.1, max N (u.2.2 + 1), N.factorial)

theorem integralReport_partrec : Partrec integralReport := by
  have hs : Computable (fun u : IntegralInput => (u.1.1, u.2.1)) :=
    (Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)
  have ht : Primrec (fun z : IntegralInput × ℕ => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hc := Primrec.nat_max.comp Primrec.snd (Primrec.succ.comp ht)
  have hargs : Primrec (fun z : IntegralInput × ℕ =>
      (z.1.1, max z.2 (z.1.2.2 + 1), z.2.factorial)) :=
    (Primrec.fst.comp Primrec.fst).pair (hc.pair (factorial_primrec.comp Primrec.snd))
  exact (seriesCut_partrec.comp hs).bind (quotientReport_partrec.comp hargs.to_comp).to₂

variable {K : Type*} [Field K] [NumberField K] {a : K} {z : 𝓞 K}
  {F G H : List (List K × K)}

theorem integralReport_correct {u : IntegralInput}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1.1)
    (hz : Represents a u.1.2.1 (z : K))
    (hf : SeriesRepresents a u.1.2.2.1 F) (hg : SeriesRepresents a u.1.2.2.2 G)
    (hi : SeriesRepresents a u.2.1 H)
    (hb : ∀ t ∈ H, t.2 ∈ (placeSupport z).integer K)
    (hid : ∀ n, seriesValue F n = seriesValue G n * seriesValue H n)
    (hne : ∀ n, u.2.2 < n → seriesValue G n ≠ 0) :
    ∃ t, integralReport u = Part.some t ∧ 0 < t.2.1 ∧
      ∀ n, codeMem t n ↔ quotientTruth (placeSupport z) F G n := by
  obtain ⟨N, hN, ht⟩ := seriesCut_correct (u := (u.1.1, u.2.1)) z hgen ha hr hi hb
  have he (n : ℕ) (hn : u.2.2 < n) : quotientTruth (placeSupport z) F G n ↔
      seriesValue H n ∈ (placeSupport z).integer K := by
    rw [quotientTruth, and_iff_right (hne n hn), hid, mul_div_cancel_left₀ _ (hne n hn)]
  have step (n : ℕ) (hn : max N (u.2.2 + 1) ≤ n) :
      quotientTruth (placeSupport z) F G (n + N.factorial) ↔
        quotientTruth (placeSupport z) F G n := by
    have hb' : u.2.2 < n := (le_max_right _ _).trans hn
    rw [he _ (hb'.trans_le (Nat.le_add_right _ _)), he n hb']
    exact ht n ((le_max_left _ _).trans hn)
  obtain ⟨t, h, _, hp, hall⟩ := quotientReport_correct (u := u.1)
    hgen ha hr hz rfl hf hg (Nat.factorial_pos N) step
  exact ⟨t, by rw [integralReport, hN, Part.bind_some]; exact h,
    by rw [hp]; exact Nat.factorial_pos _, hall⟩

end Q474.Decision.FieldCode
