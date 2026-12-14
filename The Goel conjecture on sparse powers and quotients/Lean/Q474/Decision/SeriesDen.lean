import Q474.Decision.Normalize

namespace Q474.Decision.FieldCode

def entries {α : Type*} (l : List (List α × α)) : List α :=
  l.flatMap (fun t => t.2 :: t.1)

theorem entries_primrec : Primrec (entries (α := Code)) := by
  have h : Primrec₂ (fun (_ : List (List Code × Code)) (t : List Code × Code) => t.2 :: t.1) :=
    Primrec₂.mk (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_flatMap Primrec.id h

abbrev SeriesInput := List Rational.Code × List (List Code × Code)

noncomputable def seriesDen (u : SeriesInput) : Part ℕ :=
  (findCode (Rational.coverOK u.1 (entries u.2))).map Rational.bundleDen

theorem seriesDen_partrec : Partrec seriesDen := by
  have h : Primrec₂ (fun u : SeriesInput => Rational.coverOK u.1 (entries u.2)) := by
    have ht : Primrec (fun z : SeriesInput × List (List Rational.Code) =>
        (z.1.1, entries z.1.2)) :=
      (Primrec.fst.comp Primrec.fst).pair
        (entries_primrec.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec₂.mk ((Rational.coverOK_primrec.comp ht Primrec.snd).of_eq fun _ => rfl)
  exact (findCode_partrec h).map (Rational.bundleDen_primrec.to_comp.comp Computable.snd).to₂

variable {K : Type*} [Field K] [NumberField K] {a : K} {u : SeriesInput}
  {terms : List (List K × K)}

theorem entries_represents {ps : List (List Code × Code)} (h : SeriesRepresents a ps terms) :
    List.Forall₂ (Represents a) (entries ps) (entries terms) := by
  unfold SeriesRepresents at h
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [entries, List.flatMap_cons]
    exact List.rel_append (.cons h.2 h.1) ih

theorem seriesDen_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1) (hi : SeriesRepresents a u.2 terms) :
    ∃ D, seriesDen u = Part.some D ∧ 0 < D ∧
      ∀ v ∈ entries terms, IsIntegral ℤ ((D : K) * v) := by
  have hv := entries_represents hi
  obtain ⟨qs, hqs, h⟩ := findCode_spec (Rational.coverOK_exists hr hgen hv)
  exact ⟨Rational.bundleDen qs, by rw [seriesDen, hqs, Part.map_some],
    Rational.bundleDen_pos _, Rational.coverOK_integral hr ha hv h⟩

end Q474.Decision.FieldCode
