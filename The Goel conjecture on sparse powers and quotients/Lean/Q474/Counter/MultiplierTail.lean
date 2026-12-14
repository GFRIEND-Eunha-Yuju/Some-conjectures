import Q474.Counter.SInteger
import Q474.Arithmetic.Independence
import Q474.Arithmetic.RecurrenceProgression

/-! The original counterexample with the same input lists and evaluation
homomorphism as the general Hadamard quotient theorem. -/

namespace Q474.Counter
open Q474.Arithmetic Polynomial

noncomputable def originalPolynomial (second : Bool) : ℚ[X] :=
  if second then X - 1 else 1

def originalRoot (second : Bool) : ℚˣ := if second then -1 else 1

theorem originalRoot_injective : Function.Injective originalRoot := by
  intro i j h
  have he := congrArg (fun x : ℚˣ => (x : ℚ)) h
  cases i <;> cases j
  · rfl
  · exact False.elim ((by norm_num : (1 : ℚ) ≠ -1) he)
  · exact False.elim ((by norm_num : (-1 : ℚ) ≠ 1) he)
  · rfl

theorem originalPolynomial_eval (second : Bool) (n : ℕ) :
    (originalPolynomial second).eval (n : ℚ) = originalCoefficient second n := by
  cases second <;> simp [originalPolynomial, originalCoefficient]

theorem denominator_as_input (n : ℕ) :
    polynomialSequence Finset.univ originalPolynomial originalRoot n = denominator n := by
  simp [polynomialSequence, originalPolynomial, originalRoot,
    denominator, add_comm]

theorem numerator_as_input (n : ℕ) :
    polynomialSequence (Finset.univ : Finset Unit) (fun _ => (1 : ℚ[X]))
      (fun _ => (1 : ℚˣ)) n = numerator n := by
  simp [polynomialSequence, numerator]

private theorem eval_constant_root (P : ℚ[X]) (m : ℕ) :
    recurrenceEval (Units.coeHom ℚ) m (MonoidAlgebra.single (1 : ℚˣ) P) =
      P.eval (m : ℚ) := by
  unfold recurrenceEval
  rw [orbitEval_single, map_one, one_pow, mul_one]
  rfl

private theorem eval_original (second : Bool) (M m : ℕ) :
    recurrenceEval (Units.coeHom ℚ) m
      (MonoidAlgebra.single (1 : ℚˣ) ((originalPolynomial second).comp (C 2 * X) ^ M)) =
      originalCoefficient second (2 * m) ^ M * numerator (2 * m) := by
  rw [eval_constant_root, eval_pow, eval_comp, eval_mul, eval_C, eval_X,
    ← originalPolynomial_eval, Nat.cast_mul, Nat.cast_ofNat]
  simp [numerator]

theorem original_multiplier_tail_fails (second : Bool) (M N : ℕ)
    (H : MonoidAlgebra ℚ[X] ℚˣ) :
    ¬ ∀ m ≥ N, originalCoefficient second (2 * m) ^ M * numerator (2 * m) =
      denominator (2 * m) * recurrenceEval (Units.coeHom ℚ) m H := by
  intro h
  let P := MonoidAlgebra.single (1 : ℚˣ) ((originalPolynomial second).comp (C 2 * X) ^ M)
  let Q := MonoidAlgebra.single (1 : ℚˣ) (C (2 : ℚ) * X) * H
  have evalQ (m : ℕ) :
      recurrenceEval (Units.coeHom ℚ) m Q =
        denominator (2 * m) * recurrenceEval (Units.coeHom ℚ) m H := by
    unfold Q
    rw [map_mul, eval_constant_root, eval_mul, eval_C, eval_X, denominator_even]
  have he : P = Q := by
    apply recurrence_eq_of_tail (Units.coeHom ℚ) Units.val_injective P Q N
    intro m hm
    exact (eval_original second M m).trans ((h m hm).trans (evalQ m).symm)
  apply original_multiplier_fails second M (fun m => recurrenceEval (Units.coeHom ℚ) m H)
  intro m
  rw [← eval_original, ← evalQ]
  exact congrArg (recurrenceEval (Units.coeHom ℚ) m) he

theorem original_multiplier_list_fails {ι : Type*} (second : Bool) (M N : ℕ)
    (s : Finset ι) (P : ι → ℚ[X]) (b : ι → ℚˣ) :
    ¬ ∀ m ≥ N, originalCoefficient second (2 * m) ^ M * numerator (2 * m) =
      denominator (2 * m) * polynomialSequence s P b m := by
  intro h
  apply original_multiplier_tail_fails second M N (∑ i ∈ s, MonoidAlgebra.single (b i) (P i))
  intro m hm
  rw [h m hm, map_sum]
  congr 1
  unfold polynomialSequence
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold recurrenceEval
  rw [orbitEval_single]
  rfl

end Q474.Counter
