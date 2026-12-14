import Q474.Decision.OriginalCoordinates
import Q474.Decision.BasisLift
import Q474.Arithmetic.PisotProgression

namespace Q474.Decision.FieldCode

open Q474.Arithmetic
variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {d k : ℕ}

noncomputable def codedPower (k r B : ℕ) (rows : List (List ℕ)) (terms : List (List K × K)) :
    MonoidAlgebra K (Multiplicative (Fin k → ℤ)) :=
  ∑ i : Fin terms.length, MonoidAlgebra.single (rowWeight k B (rows.getD i.val []))
    (Q474.Decision.horner 0 (terms.get i).1 * (terms.get i).2 ^ r)

theorem eval_codedPower (y : Fin k → Kˣ) (w r B m : ℕ)
    (rows : List (List ℕ)) (terms : List (List K × K)) (hne : ∀ t ∈ terms, t.2 ≠ 0)
    (hsimple : ∀ t ∈ terms, t.1.length ≤ 1)
    (h : List.Forall₂ (RowRepresents y B) rows (terms.map fun t => t.2 ^ w)) :
    orbitEval (RingHom.id K) ((Units.coeHom K).comp (basisCharacter y)) m
      (codedPower k r B rows terms) = seriesValue terms (w * m + r) := by
  have hc (i : Fin terms.length) (_ : i ∈ Finset.univ) :
      basisCharacter y (rowWeight k B (rows.getD i.val [])) = termUnit terms hne i ^ w := by
    obtain ⟨hl, hh⟩ := List.forall₂_iff_get.mp h
    have hrow : i.val < rows.length := by rw [hl, List.length_map]; exact i.isLt
    have hm : i.val < (terms.map fun t => t.2 ^ w).length := by rw [List.length_map]; exact i.isLt
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    apply eval_rowWeight
    simpa [List.getD_eq_getElem?_getD, hrow, termUnit] using hh i.val hrow hm
  have he := simple_progression_algebra Finset.univ
    (fun i => Q474.Decision.horner 0 (terms.get i).1) (termUnit terms hne) w r (basisCharacter y)
    (fun i => rowWeight k B (rows.getD i.val [])) hc m
  refine he.symm.trans ?_
  rw [seriesValue_expSum, expSum]
  apply Finset.sum_congr rfl
  intro i _
  have hl := hsimple _ (terms.get_mem i)
  have hz (l : List K) (hl' : l.length ≤ 1) (t : K) :
      Q474.Decision.horner 0 l = Q474.Decision.horner t l := by
    cases l with
    | nil => rfl
    | cons c l =>
      have hnil : l = [] := List.length_eq_zero_iff.mp (by simpa using hl')
      simp [hnil, Q474.Decision.horner]
  rw [hz _ hl ((w * m + r : ℕ) : K)]
  rfl

theorem powerCoordinates_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (hd : 0 < d)
    {L : List (List Code × Code)} {terms : List (List K × K)} (h : SeriesRepresents a L terms)
    (hne : ∀ t ∈ terms, t.2 ≠ 0) (hsimple : ∀ t ∈ terms, t.1.length ≤ 1) :
    ∃ t, originalCoordinates (rel, d, L) = Part.some t ∧
      ∃ k : ℕ, ∃ y : Fin k → Kˣ, t.1.2.map (Rational.eval a) = List.ofFn (fun i => (y i : K)) ∧
        Function.Injective (basisCharacter y) ∧
        (∀ z : Fin k → ℤ, z ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, (y i : K) ^ z i) ^ m)) ∧
        (∀ g, ∃ u : Kˣ, basisCharacter y g = u ^ autoStep rel d) ∧
        ∀ r m : ℕ, orbitEval (RingHom.id K) ((Units.coeHom K).comp (basisCharacter y)) m
          (codedPower k r t.1.1 t.2 terms) = seriesValue terms (autoStep rel d * m + r) := by
  obtain ⟨t, he, k, y, hy, hb, hrows, hi⟩ :=
    originalCoordinates_correct hgen ha hr hd h hne
  exact ⟨t, he, k, y, hy, basisCharacter_injective hb, hi, basisCharacter_lift hb,
    fun r m => eval_codedPower y _ r _ m _ terms hne hsimple hrows⟩

end Q474.Decision.FieldCode
