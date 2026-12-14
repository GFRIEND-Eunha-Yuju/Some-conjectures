import Q474.Decision.SeriesDen
import Q474.Decision.OriginalPeriod

namespace Q474.Decision.FieldCode

open NumberField

noncomputable def seriesCut (u : SeriesInput) : Part ℕ :=
  (seriesDen u).map fun D => stateBound D u.1.length u.2.length

theorem seriesCut_partrec : Partrec seriesCut := by
  have hd : Primrec (fun z : SeriesInput × ℕ => z.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec (fun z : SeriesInput × ℕ => z.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)
  have h := stateBound_primrec.comp (Primrec.snd.pair (hd.pair ht))
  exact seriesDen_partrec.map h.to_comp.to₂

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {terms : List (List K × K)}

theorem seriesValue_expSum (l : List (List K × K)) (m : ℕ) :
    seriesValue l m = expSum (fun i => (l.get i).1) (fun i => (l.get i).2) m := by
  let f := fun t : List K × K => Q474.Decision.horner (m : K) t.1 * t.2 ^ m
  have he := Fin.sum_ofFn (fun i => f (l.get i))
  rw [show (fun i => f (l.get i)) = f ∘ l.get from rfl, ← List.map_ofFn, List.ofFn_get] at he
  exact he

theorem seriesValue_period (z : 𝓞 K)
    (hb : ∀ t ∈ terms, t.2 ∈ (placeSupport z).integer K)
    {D : ℕ} (hD : 0 < D) (hi : ∀ v ∈ entries terms, IsIntegral ℤ ((D : K) * v))
    (m : ℕ) (hm : stateBound D (Module.finrank ℚ K) terms.length ≤ m) :
    seriesValue terms (m + (stateBound D (Module.finrank ℚ K) terms.length).factorial)
      ∈ (placeSupport z).integer K ↔ seriesValue terms m ∈ (placeSupport z).integer K := by
  let b := fun i => (terms.get i).2
  let c := fun i => (terms.get i).1
  have hdb (i : Fin terms.length) : IsIntegral ℤ ((D : K) * b i) :=
    hi _ (List.mem_flatMap.mpr ⟨_, terms.get_mem i, List.mem_cons_self⟩)
  have hdc (i : Fin terms.length) (x : K) (hx : x ∈ c i) : IsIntegral ℤ ((D : K) * x) :=
    hi _ (List.mem_flatMap.mpr ⟨_, terms.get_mem i, List.mem_cons_of_mem _ hx⟩)
  have h := original_period z c b (fun i => hb _ (terms.get_mem i)) D hD hdb hdc m
  rw [Fintype.card_fin] at h
  rw [seriesValue_expSum, seriesValue_expSum]
  exact h hm

theorem seriesCut_correct {u : SeriesInput} (z : 𝓞 K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1) (hi : SeriesRepresents a u.2 terms)
    (hb : ∀ t ∈ terms, t.2 ∈ (placeSupport z).integer K) :
    ∃ N, seriesCut u = Part.some N ∧ ∀ m, N ≤ m →
      (seriesValue terms (m + N.factorial) ∈ (placeSupport z).integer K ↔
       seriesValue terms m ∈ (placeSupport z).integer K) := by
  obtain ⟨D, hd, hD, hall⟩ := seriesDen_correct hgen ha hr hi
  have hdegree := hr.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp hgen)
  have hlen : u.2.length = terms.length := List.Forall₂.length_eq hi
  exact ⟨_, by rw [seriesCut, hd, Part.map_some, hdegree, hlen], seriesValue_period z hb hD hall⟩

end Q474.Decision.FieldCode
