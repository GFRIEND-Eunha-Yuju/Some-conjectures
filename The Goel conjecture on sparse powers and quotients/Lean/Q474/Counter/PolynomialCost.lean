import Q474.Counter.SupportDescent
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! Uniform logarithmic bounds for the coefficients after specialization in time. -/

open OAI.NumberTheory.Transcendence.Arith Q474.Arithmetic
open scoped Classical

namespace Q474.Counter
variable {K ι Γ : Type} [Field K] [NumberField K] [Fintype ι] [CommGroup Γ] {n : ℕ}

theorem specialized_cost [Nonempty ι] (c : ι → K) :
    localCost (coeffError c) = localCost (coeffError (0 : ι → K)) + affineHeight c := by
  have h (v : Place K) : coeffError c v - coeffError (0 : ι → K) v =
      v.weight * Real.log (v.abvMax (fun o => Option.elim o 1 c)) := by
    have he : v.abvMax (fun o => Option.elim o 1 (0 : ι → K)) = 1 := by
      refine le_antisymm ?_ (v.one_le_abvMax_elim (Set.finite_range _))
      apply Place.abvMax_le _ zero_le_one
      rintro (_|i) <;> simp
    have hp : 0 < (if v.IsInf then (Fintype.card ι : ℝ) else 1) := by
      split_ifs
      · exact_mod_cast Fintype.card_pos
      · exact zero_lt_one
    have ht := zero_lt_one.trans_le (v.one_le_abvMax_elim (Set.finite_range c))
    rw [coeffError, coeffError, coefficientBound, coefficientBound, he, mul_one,
      Real.log_mul hp.ne' ht.ne', mul_add, add_sub_cancel_left]
  rw [add_comm, ← sub_eq_iff_eq_add, localCost, localCost, ← finsum_sub_distrib
    (coeffError_finite c) (coeffError_finite (0 : ι → K)), affineHeight,
    projectiveHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _)]
  exact congrArg (fun f : Place K → ℝ => ∑ᶠ v, f v) (funext h)

theorem polynomial_log_cost (p : Polynomial K) :
    ∃ A B : ℝ, ∀ m : ℕ, 0 < m → height (p.eval (m : K)) ≤ A * Real.log m + B := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨c,d,h'⟩ := hq
    refine ⟨a + c, Real.log 2 + (b + d),fun m hm => ?_⟩
    rw [Polynomial.eval_add]
    exact (height_add_le _ _).trans (by linarith only [h m hm,h' m hm])
  | monomial d c =>
    refine ⟨d,height c,fun m hm => ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, add_comm]
    exact (height_mul_le _ _).trans_eq (by rw [height_pow, time_height m hm])

theorem support_log_cost (P : MonoidAlgebra (Polynomial K) Γ) (hp : P ≠ 0) :
    ∃ A B : ℝ, ∀ m : ℕ, 0 < m →
      localCost (coeffError (supportValues P m)) ≤ A * Real.log m + B := by
  have : Nonempty ↥P.coeff.support := Finset.nonempty_coe_sort.mpr
    (Finsupp.support_nonempty_iff.mpr fun h => hp (MonoidAlgebra.coeff_eq_zero.mp h))
  choose a b h using fun i : P.coeff.support => polynomial_log_cost (P.coeff i.val)
  refine ⟨∑ i, a i, localCost (coeffError (0 : ↥P.coeff.support → K)) + ∑ i, b i, ?_⟩
  intro m hm
  rw [specialized_cost, add_left_comm, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact add_le_add le_rfl ((affineHeight_le_sum _).trans
    (Finset.sum_le_sum fun i _ => h i m hm))

theorem family_log_cost (P : Fin n → MonoidAlgebra (Polynomial K) Γ) (hp : ∀ i, P i ≠ 0) :
    ∃ A B : ℝ, ∀ m : ℕ, 0 < m →
      (∑ i, localCost (coeffError (supportValues (P i) m))) ≤ A * Real.log m + B := by
  choose a b h using fun i => support_log_cost (P i) (hp i)
  refine ⟨∑ i, a i, ∑ i, b i, fun m hm => ?_⟩
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i m hm

end Q474.Counter
