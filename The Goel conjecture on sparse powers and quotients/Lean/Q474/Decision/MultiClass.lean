import Q474.Decision.CommonCut
import Q474.Decision.QuotientReport

namespace Q474.Decision.FieldCode

open NumberField

/-- Input, possible quotient series, step and the index from which the class
descriptions hold. A class flag is unnecessary. -/
abbrev ClassInput := QuotientInput × List (List (List Code × Code)) × ℕ × ℕ

noncomputable def classReport (u : ClassInput) : Part PeriodicCode :=
  (seriesCut (u.1.1, u.2.1.flatten)).bind fun N =>
    quotientReport (u.1, max u.2.2.2 N * u.2.2.1, u.2.2.1 * N.factorial)

theorem classReport_partrec : Partrec classReport := by
  have hs : Primrec (fun u : ClassInput => (u.1.1, u.2.1.flatten)) :=
    (Primrec.fst.comp Primrec.fst).pair (Primrec.list_flatten.comp
      (Primrec.fst.comp Primrec.snd))
  have ht : Primrec (fun z : ClassInput × ℕ => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hw := Primrec.fst.comp ht
  have hc := Primrec.nat_mul.comp (Primrec.nat_max.comp (Primrec.snd.comp ht) Primrec.snd) hw
  have hp := Primrec.nat_mul.comp hw (factorial_primrec.comp Primrec.snd)
  have hargs : Primrec (fun z : ClassInput × ℕ =>
      (z.1.1, max z.1.2.2.2 z.2 * z.1.2.2.1, z.1.2.2.1 * z.2.factorial)) :=
    (Primrec.fst.comp Primrec.fst).pair (hc.pair hp)
  exact (seriesCut_partrec.comp hs.to_comp).bind (quotientReport_partrec.comp hargs.to_comp).to₂

variable {K : Type*} [Field K] [NumberField K] {a : K} {z : 𝓞 K}
  {F G : List (List K × K)} {Hs : List (List (List K × K))}

theorem classReport_correct {u : ClassInput}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1.1)
    (hz : Represents a u.1.2.1 (z : K))
    (hf : SeriesRepresents a u.1.2.2.1 F) (hg : SeriesRepresents a u.1.2.2.2 G)
    (hi : List.Forall₂ (SeriesRepresents a) u.2.1 Hs) (hw : 0 < u.2.2.1)
    (h : ∀ r, r < u.2.2.1 →
      (∀ m, u.2.2.2 ≤ m → ¬ quotientTruth (placeSupport z) F G (u.2.2.1 * m + r)) ∨
      ∃ H ∈ Hs, (∀ t ∈ H, t.2 ∈ (placeSupport z).integer K) ∧
        ∀ m, u.2.2.2 ≤ m → (quotientTruth (placeSupport z) F G (u.2.2.1 * m + r) ↔
          seriesValue H m ∈ (placeSupport z).integer K)) :
    ∃ t, classReport u = Part.some t ∧ 0 < t.2.1 ∧
      ∀ n, codeMem t n ↔ quotientTruth (placeSupport z) F G n := by
  have hflat : SeriesRepresents a u.2.1.flatten Hs.flatten := by
    unfold SeriesRepresents at hi ⊢
    exact List.rel_flatten hi
  obtain ⟨N, hN, ht⟩ := flattenedCut_correct (u := (u.1.1, u.2.1.flatten)) (Hs := Hs)
    z hgen ha hr hflat
  have step (r : ℕ) (hr' : r < u.2.2.1) (m : ℕ) (hm : max u.2.2.2 N ≤ m) :
      quotientTruth (placeSupport z) F G (u.2.2.1 * (m + N.factorial) + r) ↔
        quotientTruth (placeSupport z) F G (u.2.2.1 * m + r) := by
    have hm₁ := (le_max_left _ _).trans hm
    have hm₂ := hm₁.trans (Nat.le_add_right m N.factorial)
    rcases h r hr' with hempty | ⟨H, hH, hb, hs⟩
    · exact iff_of_false (hempty _ hm₂) (hempty _ hm₁)
    · rw [hs _ hm₂, hs m hm₁]
      exact ht H hH hb m ((le_max_right _ _).trans hm)
  have hp := Nat.mul_pos hw (Nat.factorial_pos N)
  obtain ⟨t, h, _, hp', hall⟩ := quotientReport_correct (u := u.1)
    hgen ha hr hz rfl hf hg hp (classStep (P := quotientTruth (placeSupport z) F G) hw step)
  exact ⟨t, by rw [classReport, hN, Part.bind_some]; exact h, hp'.symm ▸ hp, hall⟩

end Q474.Decision.FieldCode
