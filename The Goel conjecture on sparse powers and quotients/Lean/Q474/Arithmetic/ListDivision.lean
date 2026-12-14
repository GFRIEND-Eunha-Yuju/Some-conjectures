import Q474.Arithmetic.ListZero
import Q474.Arithmetic.EffectiveDivision

/-! The search for a quotient works with lists in the original field.
Its verifier uses neither a lattice basis nor a bound for the support. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K : Type*} [Field K]

def quotientDifference (F G H : List (K × Polynomial K)) : List (K × Polynomial K) :=
  F ++ G.flatMap fun g => H.map fun h => (g.1 * h.1, -(g.2 * h.2))

theorem evalTermList_append (F G : List (K × Polynomial K)) (m : ℕ) :
    evalTermList (F ++ G) m = evalTermList F m + evalTermList G m := by
  simp only [evalTermList, List.map_append, List.sum_append]

theorem quotientDifference_eval (F G H : List (K × Polynomial K)) (m : ℕ) :
    evalTermList (quotientDifference F G H) m =
      evalTermList F m - evalTermList G m * evalTermList H m := by
  have ht (g : K × Polynomial K) :
      evalTermList (H.map fun h => (g.1 * h.1, -(g.2 * h.2))) m =
        -(g.2.eval (m : K) * g.1 ^ m * evalTermList H m) := by
    induction H with
    | nil => simp [evalTermList]
    | cons h l ih =>
      rw [List.map_cons, evalTermList_cons, evalTermList_cons h, ih,
        Polynomial.eval_neg, Polynomial.eval_mul, mul_pow]
      ring
  rw [quotientDifference, evalTermList_append, sub_eq_add_neg]
  apply congrArg (evalTermList F m + ·)
  induction G with
  | nil => simp [evalTermList]
  | cons g l ih =>
    rw [List.flatMap_cons, evalTermList_append, ht, ih, evalTermList_cons g]
    ring

theorem effective_reducedTerms :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT L : List (K × Polynomial K), getE (reducedTerms L)) := by
  eff_intro' K L
  eff_have : getE (mergeProgression L 1 0)
  · eff_apply effective_mergeProgression K L 1 0 <;> eff
  unfold reducedTerms
  eff

theorem quotient_verification [CharZero K] (F G H : List (K × Polynomial K)) :
    reducedTerms (quotientDifference F G H) = [] ↔
      ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList H m := by
  rw [reducedTerms_nil _ 1, max_self]
  simp only [quotientDifference_eval, sub_eq_zero]

theorem effective_check_quotient :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (F G H : List (K × Polynomial K)),
        getE (∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList H m)) := by
  eff_intro' K F G H
  rw [← quotient_verification]
  eff_have : getE (quotientDifference F G H)
  · unfold quotientDifference
    eff
  eff_have : getE (reducedTerms (quotientDifference F G H))
  · eff_apply effective_reducedTerms K _ <;> eff
  eff

theorem effective_search_quotient :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (F G : List (K × Polynomial K)),
      ALL (_ : ∃ H, ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList H m),
      FIND H : List (K × Polynomial K),
        ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList H m) := by
  eff_intro' K F G h
  eff_search
  · exact h
  · eff
  · eff_intro L
    eff_apply can_semi_of_decide
    eff_apply effective_check_quotient K F G L <;> eff

theorem effective_list_quotient :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (F G : List (K × Polynomial K)),
      ALL (_ : ∃ H, ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList H m),
      FIND H : List (K × Polynomial K),
        (H.map Prod.fst).Nodup ∧ (∀ z ∈ H, z.1 ≠ 0 ∧ z.2 ≠ 0) ∧
        ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList H m) := by
  eff_intro' K F G h
  eff_obtain H hH := effective_search_quotient K F G h
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use reducedTerms H
  · eff_apply effective_reducedTerms K H <;> eff
  refine ⟨reducedTerms_nodup H, reducedTerms_nonzero H, fun m hm => ?_⟩
  rw [reducedTerms_eval H m hm, hH m hm]

end
end Q474.Arithmetic
