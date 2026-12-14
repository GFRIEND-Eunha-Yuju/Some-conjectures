import Q474.Arithmetic.ListZero
import Q474.Arithmetic.ExternalRoots
import Q474.Decision.FieldSemantics
import Q474.Decision.Expansion

/-! Convert a list witness to and from a recurrence. A reduced witness
has no spurious bases, even if the search ranges over the entire field. -/
namespace Q474.Arithmetic
noncomputable section
open MonoidAlgebra Q474.Decision Q474.Decision.FieldCode
variable {K Γ : Type*} [Field K] [CommGroup Γ]

def toSeries (L : List (K × Polynomial K)) : List (List K × K) :=
  L.map fun z => (coefficients z.2.coeff (z.2.natDegree + 1), z.1)

theorem toSeries_eval (L : List (K × Polynomial K)) (m : ℕ) :
    seriesValue (toSeries L) m = evalTermList L m := by
  simp only [seriesValue, toSeries, List.map_map, Function.comp_def, horner_eval, evalTermList]

theorem termList_exists (χ : Γ →* K) (P : MonoidAlgebra (Polynomial K) Γ) :
    ∃ L : List (K × Polynomial K), ∀ m, evalTermList L m = recurrenceEval χ m P := by
  let e := (Fintype.equivFin ↥(P.coeff.support)).symm
  refine ⟨List.ofFn (fun j => (χ (e j).val, P.coeff (e j).val)), fun m => ?_⟩
  let f := fun i : P.coeff.support => (P.coeff i.val).eval (m : K) * χ i.val ^ m
  rw [evalTermList, List.map_ofFn]
  change (List.ofFn (fun j => f (e j))).sum = _
  rw [Fin.sum_ofFn, Equiv.sum_comp e f, recurrence_expansion]
  exact Finset.sum_attach P.coeff.support (fun i => (P.coeff i).eval (m : K) * χ i ^ m)

def listAlgebra (L : List (K × Polynomial K)) (h : ∀ z ∈ L, z.1 ≠ 0) :
    MonoidAlgebra (Polynomial K) Kˣ :=
  ∑ i : Fin L.length, single (Units.mk0 (L.get i).1 (h _ (List.get_mem _ i))) (L.get i).2

theorem listAlgebra_eval (L : List (K × Polynomial K)) (h : ∀ z ∈ L, z.1 ≠ 0) (m : ℕ) :
    recurrenceEval (Units.coeHom K) m (listAlgebra L h) = evalTermList L m := by
  rw [termList_expansion, listAlgebra, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [recurrenceEval, orbitEval_single]
  rfl

theorem listAlgebra_coeff (L : List (K × Polynomial K)) (h : ∀ z ∈ L, z.1 ≠ 0)
    (hd : (L.map Prod.fst).Nodup) (z : K × Polynomial K) (hz : z ∈ L) :
    (listAlgebra L h).coeff (Units.mk0 z.1 (h z hz)) = z.2 := by
  classical
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
  rw [listAlgebra, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i
    (Finset.mem_univ _)]
  · rw [coeff_single, Finsupp.single_eq_same]
  · intro j _ hj
    rw [coeff_single, Finsupp.single_apply]
    exact ite_eq_right (fun he => hj (roots_injective L hd (congrArg Units.val he)))

variable [CharZero K]

theorem recovered_bases (χ : Γ →* Kˣ) (P : MonoidAlgebra (Polynomial K) Γ)
    (L : List (K × Polynomial K)) (hd : (L.map Prod.fst).Nodup)
    (hn : ∀ z ∈ L, z.1 ≠ 0 ∧ z.2 ≠ 0) (M : ℕ)
    (he : ∀ m ≥ M, evalTermList L m = recurrenceEval ((Units.coeHom K).comp χ) m P) :
    ∀ t ∈ toSeries L, ∃ γ ∈ P.coeff.support, (χ γ : K) = t.2 := by
  classical
  intro t ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  let h := fun a ha => (hn a ha).1
  have heq : listAlgebra L h = mapDomainRingHom (Polynomial K) χ P := by
    refine recurrence_eq_of_tail (Units.coeHom K) (fun _ _ e => Units.ext e) _ _ M ?_
    intro m hm
    rw [listAlgebra_eval, eval_embedding, he m hm]
  have hp := listAlgebra_coeff L h hd z hz
  rw [heq, ← sum_coeff_single P] at hp
  simp only [Finsupp.sum, map_sum, embed_term, coeff_sum, Finsupp.finsetSum_apply] at hp
  by_contra hbad
  apply (hn z hz).2
  rw [← hp]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [coeff_single, Finsupp.single_apply]
  exact ite_eq_right (fun he' => hbad ⟨i, hi, congrArg Units.val he'⟩)

end
end Q474.Arithmetic
