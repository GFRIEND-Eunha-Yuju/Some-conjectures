import Mathlib.Algebra.MvPolynomial.PDeriv
import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing

namespace Bridge434.Jac

open scoped DualNumber
open MvPolynomial

def dualPoint {k σ : Type*} (a w : σ → k) (i : σ) : k[ε] := ⟨a i, w i⟩

@[simp] theorem dualPoint_fst {k σ : Type*} (a w : σ → k) (i : σ) :
    TrivSqZeroExt.fst (dualPoint a w i) = a i := rfl

@[simp] theorem dualPoint_snd {k σ : Type*} (a w : σ → k) (i : σ) :
    TrivSqZeroExt.snd (dualPoint a w i) = w i := rfl

theorem aeval_dual {K k σ : Type*} [Field K] [Field k] [Algebra K k]
    [Fintype σ] (a w : σ → k) (p : MvPolynomial σ K) :
    TrivSqZeroExt.fst (aeval (dualPoint a w) p) = aeval a p ∧
    TrivSqZeroExt.snd (aeval (dualPoint a w) p) =
      ∑ i, aeval a (pderiv i p) * w i := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact ⟨rfl, rfl⟩
  | add p q hp hq =>
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      hp.1, hp.2, hq.1, hq.2, add_mul, Finset.sum_add_distrib] <;> constructor <;> trivial
  | mul_X p j hp =>
    constructor
    · rw [map_mul, TrivSqZeroExt.fst_mul, hp.1, aeval_X, map_mul, aeval_X] <;> rfl
    · rw [map_mul, DualNumber.snd_mul, hp.1, hp.2, aeval_X, dualPoint_snd, dualPoint_fst]
      simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
      rw [add_comm, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        exact mul_right_comm _ _ _
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [pderiv_X, Ne.symm hij]
        · simp

end Bridge434.Jac
