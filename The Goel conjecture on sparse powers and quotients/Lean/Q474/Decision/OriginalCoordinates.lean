import Q474.Decision.WordCoordinates
import Q474.Decision.AutomaticBasis

namespace Q474.Decision.FieldCode

abbrev BasisReport := BasisData × List (List ℕ)

def buildReport (u : OriginalBasisInput) (t : BasisData) : BasisReport :=
  (t, coordinateRows (u.1, t.1, polyPrograms t.2)
    (poweredPrograms (autoStep u.1 u.2.1) (seriesBases u.2.2)))

theorem buildReport_primrec : Primrec₂ buildReport := by
  have hr : Primrec (fun z : OriginalBasisInput × BasisData => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hx : Primrec (fun z : OriginalBasisInput × BasisData => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have ht : Primrec (fun z : OriginalBasisInput × BasisData => z.2) := Primrec.snd
  have hw := autoStep_primrec.comp hr (Primrec.fst.comp hx)
  have hy := polyPrograms_primrec.comp (Primrec.snd.comp ht)
  have hp := poweredPrograms_primrec.comp hw (seriesBases_primrec.comp (Primrec.snd.comp hx))
  have h := ht.pair (coordinateRows_primrec.comp (hr.pair ((Primrec.fst.comp ht).pair hy)) hp)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

noncomputable def originalCoordinates (u : OriginalBasisInput) : Part BasisReport :=
  (originalBasis u).map (buildReport u)

theorem originalCoordinates_partrec : Partrec originalCoordinates :=
  originalBasis_partrec.map buildReport_primrec.to_comp

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {d : ℕ}

theorem originalCoordinates_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (hd : 0 < d)
    {L : List (List Code × Code)} {terms : List (List K × K)} (h : SeriesRepresents a L terms)
    (hne : ∀ t ∈ terms, t.2 ≠ 0) :
    ∃ t, originalCoordinates (rel, d, L) = Part.some t ∧
      ∃ k : ℕ, ∃ y : Fin k → Kˣ, t.1.2.map (Rational.eval a) = List.ofFn (fun i => (y i : K)) ∧
        WordBasis (fun i : Fin terms.length =>
          Units.mk0 (terms.get i).2 (hne _ (terms.get_mem i)) ^ autoStep rel d) y t.1.1 ∧
        List.Forall₂ (RowRepresents y t.1.1) t.2 (terms.map fun u => u.2 ^ autoStep rel d) ∧
        ∀ w : Fin k → ℤ, w ≠ 0 →
          Function.Injective (fun m : ℕ => (∏ i, (y i : K) ^ w i) ^ m) := by
  obtain ⟨t, he, k, y, hy, hb⟩ := originalBasis_correct hgen ha hr hd h hne
  refine ⟨buildReport (rel, d, L) t, by rw [originalCoordinates, he, Part.map_some],
    k, y, hy, hb, ?_, hb.independent⟩
  have hrep := polyPrograms_spec a t.2
  rw [hy] at hrep
  let w := autoStep rel d
  let x := fun i : Fin terms.length => Units.mk0 (terms.get i).2 (hne _ (terms.get_mem i)) ^ w
  have hxs : (terms.map fun u => u.2 ^ w) = List.ofFn (fun i => (x i : K)) := by
    simp only [x, Units.val_pow_eq_pow_val]
    change _ = List.ofFn ((fun u : List K × K => u.2 ^ w) ∘ terms.get)
    rw [← List.map_ofFn, List.ofFn_get]
  have hp := poweredPrograms_spec w (seriesBases_spec h)
  simp only [List.map_map, Function.comp_def] at hp
  have hp' := hp
  rw [hxs] at hp'
  exact coordinateRows_correct hr y hrep hp t.1
    ((coversWords_units hr y hrep x hp' t.1).mpr hb.2.2)

end Q474.Decision.FieldCode
