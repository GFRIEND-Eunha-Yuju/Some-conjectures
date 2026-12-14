import Q474.Decision.OriginalCoordinates
import Q474.Decision.TorusSeries

namespace Q474.Decision.FieldCode

open Q474.Geometry

variable {K : Type} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {d k : ℕ}

theorem class_zero_dichotomy (y : Fin k → Kˣ)
    (hind : ∀ u : Fin k → ℤ, u ≠ 0 →
      Function.Injective (fun m : ℕ => (∏ i, (y i : K) ^ u i) ^ m))
    (w r B : ℕ) (rows : List (List ℕ)) (terms : List (List K × K))
    (h : List.Forall₂ (RowRepresents y B) rows (terms.map fun t => t.2 ^ w)) :
    (classLaurent k w r B rows terms = 0 ∧ ∀ m : ℕ, 0 < m → seriesValue terms (w * m + r) = 0) ∨
    (classLaurent k w r B rows terms ≠ 0 ∧
      ∃ b : ℕ, ∀ m : ℕ, b < m → seriesValue terms (w * m + r) ≠ 0) := by
  by_cases he : classLaurent k w r B rows terms = 0
  · left
    refine ⟨he, fun m hm => ?_⟩
    rw [← eval_classLaurent y w r B m hm rows terms h, he, map_zero]
  · right
    obtain ⟨b, hb⟩ := torus_nonzero (fun i => (y i : K)) (fun i => (y i).ne_zero) hind _ he
    refine ⟨he, b, fun m hm => ?_⟩
    rw [← eval_classLaurent y w r B m (by omega) rows terms h]
    exact hb m hm

theorem original_zero_classes (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (hd : 0 < d)
    {L : List (List Code × Code)} {terms : List (List K × K)} (h : SeriesRepresents a L terms)
    (hne : ∀ t ∈ terms, t.2 ≠ 0) :
    ∃ t, originalCoordinates (rel, d, L) = Part.some t ∧
      ∀ r : ℕ, let P := classLaurent t.1.2.length (autoStep rel d) r t.1.1 t.2 terms;
        (P = 0 ∧ ∀ m : ℕ, 0 < m → seriesValue terms (autoStep rel d * m + r) = 0) ∨
        (P ≠ 0 ∧ ∃ b : ℕ, ∀ m : ℕ, b < m → seriesValue terms (autoStep rel d * m + r) ≠ 0) := by
  obtain ⟨t, he, k, y, hy, _, hrows, hind⟩ :=
    originalCoordinates_correct hgen ha hr hd h hne
  have hl : t.1.2.length = k := by simpa using congrArg List.length hy
  refine ⟨t, he, fun r => ?_⟩
  dsimp only
  rw [hl]
  exact class_zero_dichotomy y hind _ _ _ _ _ hrows

end Q474.Decision.FieldCode
