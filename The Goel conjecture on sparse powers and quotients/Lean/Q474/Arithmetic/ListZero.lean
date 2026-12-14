import Q474.Arithmetic.EffectiveMerge
import Q474.Arithmetic.Independence
import Mathlib.Data.List.Nodup

/-! Decide an identity on a tail by removing the zero base and testing
the coefficients after merging. -/
namespace Q474.Arithmetic
noncomputable section
open Classical
variable {K : Type*} [Field K]

def reducedTerms (L : List (K × Polynomial K)) : List (K × Polynomial K) :=
  (mergeProgression L 1 0).filter fun z => decide (z.1 ≠ 0 ∧ z.2 ≠ 0)

theorem reducedTerms_nonzero (L : List (K × Polynomial K)) :
    ∀ z ∈ reducedTerms L, z.1 ≠ 0 ∧ z.2 ≠ 0 :=
  fun _ hz => of_decide_eq_true (List.mem_filter.mp hz).2

theorem reducedTerms_nodup (L : List (K × Polynomial K)) :
    ((reducedTerms L).map Prod.fst).Nodup :=
  (mergeProgression_nodup L 1 0).sublist (List.filter_sublist.map _)

theorem reducedTerms_eval (L : List (K × Polynomial K)) (m : ℕ) (hm : 0 < m) :
    evalTermList (reducedTerms L) m = evalTermList L m := by
  have h (l : List (K × Polynomial K)) :
      evalTermList (l.filter fun z => decide (z.1 ≠ 0 ∧ z.2 ≠ 0)) m = evalTermList l m := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.filter_cons]
      by_cases hb : z.1 = 0
      · simp only [hb, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
          ↓reduceIte, ih, evalTermList_cons, zero_pow hm.ne', mul_zero, zero_add]
      by_cases hp : z.2 = 0
      · simp only [hp, ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, ih, evalTermList_cons, Polynomial.eval_zero, zero_mul, zero_add]
      rw [ite_eq_left (decide_eq_true ⟨hb, hp⟩), evalTermList_cons, evalTermList_cons z l, ih]
  rw [reducedTerms, h, mergeProgression_eval, one_mul, add_zero]

theorem termList_expansion (L : List (K × Polynomial K)) (m : ℕ) :
    evalTermList L m = ∑ i : Fin L.length, (L.get i).2.eval (m : K) * (L.get i).1 ^ m := by
  let f := fun z : K × Polynomial K => z.2.eval (m : K) * z.1 ^ m
  have h := Fin.sum_ofFn (fun i => f (L.get i))
  rw [show (fun i => f (L.get i)) = f ∘ L.get from rfl, ← List.map_ofFn, List.ofFn_get] at h
  exact h

theorem roots_injective (L : List (K × Polynomial K)) (h : (L.map Prod.fst).Nodup) :
    Function.Injective (fun i => (L.get i).1) := by
  intro i j hij
  have hi : i.val < (L.map Prod.fst).length := by simp
  have hj : j.val < (L.map Prod.fst).length := by simp
  apply Fin.ext
  apply (h.getElem_inj_iff (hi := hi) (hj := hj)).mp
  simpa only [List.getElem_map, List.get_eq_getElem] using hij

variable [CharZero K]

theorem reducedTerms_nil (L : List (K × Polynomial K)) (M : ℕ) :
    reducedTerms L = [] ↔ ∀ m ≥ max 1 M, evalTermList L m = 0 := by
  constructor
  · intro he m hm
    rw [← reducedTerms_eval L m ((le_max_left _ _).trans hm), he]
    rfl
  intro h
  have hi := independent_polynomial_exponential Finset.univ _
    (roots_injective _ (reducedTerms_nodup L))
    (fun i => (reducedTerms_nonzero L _ (List.get_mem _ i)).1)
    (fun i => ((reducedTerms L).get i).2) (max 1 M)
    (fun m hm => by
      rw [← termList_expansion, reducedTerms_eval L m ((le_max_left _ _).trans hm), h m hm])
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
  exact (reducedTerms_nonzero L _ (List.get_mem _ i)).2 (hi i (Finset.mem_univ _))

end
end Q474.Arithmetic
