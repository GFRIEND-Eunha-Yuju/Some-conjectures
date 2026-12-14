import Q474.Decision.MultiClass
import Q474.Arithmetic.HadamardClasses

namespace Q474.Decision.FieldCode

open NumberField Q474.Arithmetic IsDedekindDomain

variable {K Γ : Type*} [Field K] [NumberField K] [CommGroup Γ]

/-- All residue classes use the original support. A quotient need only be listed
when the denominator is nonzero and every base of the quotient is S-integral. -/
theorem classified_report {u : ClassInput} {a : K} {z : 𝓞 K}
    {A B : List (List K × K)} {Hs : List (List (List K × K))}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1.1)
    (hz : Represents a u.1.2.1 (z : K))
    (hf : SeriesRepresents a u.1.2.2.1 A) (hg : SeriesRepresents a u.1.2.2.2 B)
    (hi : List.Forall₂ (SeriesRepresents a) u.2.1 Hs) (hw : 0 < u.2.2.1)
    (χ : Fin u.2.2.1 → Γ →* K)
    (F G : Fin u.2.2.1 → MonoidAlgebra (Polynomial K) Γ)
    (hF : ∀ (r : Fin u.2.2.1) m, seriesValue A (u.2.2.1 * m + r.val) = recurrenceEval (χ r) m (F r))
    (hG : ∀ (r : Fin u.2.2.1) m, seriesValue B (u.2.2.1 * m + r.val) = recurrenceEval (χ r) m (G r))
    (hn : ∀ r, G r ≠ 0 → ∀ m ≥ u.2.2.2, recurrenceEval (χ r) m (G r) ≠ 0)
    (hd : ∀ r, ¬ G r ∣ F r → ∀ m, Hits (χ r) (placeSupport z) (F r) (G r) m → m < u.2.2.2)
    (hp : ∀ r, G r ≠ 0 → ∀ H, F r = G r * H → ∀ γ ∈ H.coeff.support,
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ placeSupport z →
        1 < v.valuation K (χ r γ) → ∀ m, recurrenceEval (χ r) m H ∈ (placeSupport z).integer K →
          m < u.2.2.2)
    (hlist : ∀ r, G r ≠ 0 → ∀ H, F r = G r * H →
      (∀ γ ∈ H.coeff.support, χ r γ ∈ (placeSupport z).integer K) → seriesTerms (χ r) H ∈ Hs) :
    ∃ t, classReport u = Part.some t ∧ 0 < t.2.1 ∧
      ∀ n, codeMem t n ↔ quotientTruth (placeSupport z) A B n := by
  apply classReport_correct hgen ha hr hz hf hg hi hw
  intro r hr'
  let i : Fin u.2.2.1 := ⟨r, hr'⟩
  exact quotient_class (χ i) (placeSupport z) (F i) (G i) A B _ r _
    (hF i) (hG i) (hn i) (hd i) (hp i) Hs (hlist i)

end Q474.Decision.FieldCode
