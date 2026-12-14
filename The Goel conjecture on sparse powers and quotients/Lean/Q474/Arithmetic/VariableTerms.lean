import Q474.Arithmetic.VariableBasis
import Q474.Counter.Recurrence
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Q474.Arithmetic

open Q474.Decision Q474.Decision.FieldCode Q474.Counter Polynomial

variable {K : Type} [Field K] [NumberField K]

def TermsTest (f : ℚ[X]) (u : ℕ → ℤ) (terms : List (List K × K)) : Prop :=
  terms.length = f.natDegree ∧ (terms.map Prod.snd).Nodup ∧
    (∀ t ∈ terms, (f.map (algebraMap ℚ K)).IsRoot t.2 ∧ t.1.length = 1 ∧
      Q474.Decision.horner 0 t.1 ≠ 0) ∧
    ∀ n < f.natDegree, seriesValue terms n = (u n : K)

variable {f : ℚ[X]} [IsSplittingField ℚ K f]

set_option synthInstance.maxSize 1800 in
theorem variable_terms_exists (hf : Irreducible f) (hd : 1 < f.natDegree)
    (hnt : ∀ i j : f.rootSet K, i ≠ j →
      ¬ IsOfFinOrder (splittingRootUnit hf hd i / splittingRootUnit hf hd j))
    (u : ℕ → ℤ) (hu : ∃ n, u n ≠ 0)
    (hrec : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * (u (n + i) : ℚ) = 0) :
    ∃ terms : List (List K × K), TermsTest f u terms := by
  classical
  obtain ⟨c, hc, hval, _⟩ := recurrence_forms hf hd hnt u hu hrec
  let e := (Fintype.equivFin (f.rootSet K)).symm
  let terms := List.ofFn (fun i => ([c (e i)], (e i).val))
  refine ⟨terms, ?_, ?_, ?_, ?_⟩
  · rw [show terms.length = Fintype.card (f.rootSet K) from List.length_ofFn]
    exact splitting_rootSet_card hf
  · unfold terms
    rw [List.map_ofFn, List.nodup_ofFn]
    intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    refine ⟨splittingRootUnit_isRoot hf hd (e i), rfl, ?_⟩
    simpa [Q474.Decision.horner] using hc (e i)
  · intro n _
    let g := fun i : f.rootSet K => c i * i.val ^ n
    simp only [seriesValue, terms, List.map_ofFn, Function.comp_def,
      Q474.Decision.horner, mul_zero, add_zero]
    change (List.ofFn (fun j => g (e j))).sum = _
    rw [Fin.sum_ofFn, Equiv.sum_comp e g]
    exact (hval n).symm

set_option synthInstance.maxSize 1800 in
set_option maxHeartbeats 1000000 in
theorem TermsTest.correct (hf : Irreducible f) (hd : 1 < f.natDegree)
    (hnt : ∀ i j : f.rootSet K, i ≠ j →
      ¬ IsOfFinOrder (splittingRootUnit hf hd i / splittingRootUnit hf hd j))
    (u : ℕ → ℤ)
    (hrec : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * (u (n + i) : ℚ) = 0)
    {terms : List (List K × K)} (ht : TermsTest f u terms) :
    ∃ hne : ∀ t ∈ terms, t.2 ≠ 0,
      (∀ t ∈ terms, t.1.length ≤ 1) ∧ Irreducible f ∧
      (∀ i, (f.map (algebraMap ℚ K)).IsRoot (termUnit terms hne i : K)) ∧
      (∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (termUnit terms hne i : K) = x) ∧
      (∀ i j, i ≠ j → ¬ IsOfFinOrder (termUnit terms hne i / termUnit terms hne j)) ∧
      1 < terms.length ∧
      (∀ i : Fin terms.length, Q474.Decision.horner 0 (terms.get i).1 ≠ 0) ∧
      ∀ n, seriesValue terms n = (u n : K) := by
  classical
  obtain ⟨hlen, hnodup, hterms, hinit⟩ := ht
  have hroot (t) (ht : t ∈ terms) : t.2 ∈ f.rootSet K := by
    apply mem_rootSet.mpr
    exact ⟨hf.ne_zero, by simpa only [IsRoot.def, eval_map_algebraMap] using (hterms t ht).1⟩
  have hne : ∀ t ∈ terms, t.2 ≠ 0 := fun t ht => rootSet_ne_zero hf hd (hroot t ht)
  let index : Fin terms.length → f.rootSet K :=
    fun i => ⟨(terms.get i).2, hroot _ (terms.get_mem i)⟩
  have hi : Function.Injective index := by
    intro i j hij
    have hi' : i.val < (terms.map Prod.snd).length := by simp
    have hj' : j.val < (terms.map Prod.snd).length := by simp
    apply Fin.ext
    apply (hnodup.getElem_inj_iff (hi := hi') (hj := hj')).mp
    have he : (terms.get i).2 = (terms.get j).2 := congrArg Subtype.val hij
    simpa only [List.getElem_map, List.get_eq_getElem] using he
  have hs : Function.Surjective index := by
    refine ((Fintype.bijective_iff_injective_and_card index).mpr ⟨hi, ?_⟩).2
    rw [Fintype.card_fin, hlen, splitting_rootSet_card hf]
  have hb (i) : (f.map (algebraMap ℚ K)).IsRoot (termUnit terms hne i : K) :=
    (hterms _ (terms.get_mem i)).1
  refine ⟨hne, fun t ht => (hterms t ht).2.1.le, hf, hb, ?_, ?_, by omega,
    fun i => (hterms _ (terms.get_mem i)).2.2, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := splittingRootUnit_complete hf hd x hx
    obtain ⟨i, rfl⟩ := hs j
    exact ⟨i, rfl⟩
  · intro i j hij
    exact hnt (index i) (index j) (hi.ne hij)
  · let c := fun i : Fin terms.length => Q474.Decision.horner 0 (terms.get i).1
    have he (n : ℕ) : seriesValue terms n = ∑ i, c i * (termUnit terms hne i : K) ^ n := by
      rw [seriesValue_expSum, expSum]
      apply Finset.sum_congr rfl
      intro i _
      have hl := (hterms _ (terms.get_mem i)).2.1
      have hs : ∃ z, (terms.get i).1 = [z] := by
        cases hx : (terms.get i).1 with
        | nil => rw [hx] at hl; contradiction
        | cons z zs =>
          rw [hx] at hl
          have hz : zs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
          exact ⟨z, by rw [hz]⟩
      obtain ⟨z, hz⟩ := hs
      change Q474.Decision.horner (n : K) (terms.get i).1 * (terms.get i).2 ^ n =
        Q474.Decision.horner 0 (terms.get i).1 * (terms.get i).2 ^ n
      rw [hz]
      simp [Q474.Decision.horner]
    refine recurrence_initial_unique hf.ne_zero (seriesValue terms) (fun n => (u n : K))
      ?_ (recurrence_map_rat u hrec) hinit
    intro n
    simp only [he]
    exact rootFamily_recurrence (termUnit terms hne) hb c n

set_option synthInstance.maxSize 1800 in
theorem variable_nondegenerate_of_complex (hf : Irreducible f) (hd : 1 < f.natDegree)
    (hnt : ∀ i j : f.rootSet ℂ, i ≠ j →
      ¬ IsOfFinOrder (splittingRootUnit hf hd i / splittingRootUnit hf hd j))
    (L : Type) [Field L] [NumberField L] :
    ∀ i j : f.rootSet L, i ≠ j →
      ¬ IsOfFinOrder (splittingRootUnit hf hd i / splittingRootUnit hf hd j) := by
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let index : f.rootSet L → f.rootSet ℂ := fun i => ⟨φ i.val, rootSet_mapsTo φ i.property⟩
  intro i j hij h
  obtain ⟨w, hw, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  rw [div_pow, div_eq_one] at he
  have hp : i.val ^ w = j.val ^ w := by
    simpa only [Units.val_pow_eq_pow_val, splittingRootUnit_val] using
      congrArg (fun x : Lˣ => (x : L)) he
  have hi : index i = index j := by
    apply rootFamily_pow_injective (splittingRootUnit hf hd) hnt hw
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, splittingRootUnit_val, index, ← map_pow, hp]
  exact hij (Subtype.ext (φ.injective (congrArg Subtype.val hi)))

end Q474.Arithmetic


