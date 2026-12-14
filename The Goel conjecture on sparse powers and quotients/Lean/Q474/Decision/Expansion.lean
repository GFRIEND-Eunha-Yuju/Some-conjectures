import Q474.Decision.ResidueState
import Q474.Arithmetic.Evaluation
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace Q474.Decision

variable {R : Type*} [CommRing R]

theorem horner_snoc (x a : R) (cs : List R) :
    horner x (cs ++ [a]) = horner x cs + a * x ^ cs.length := by
  induction cs with
  | nil => simp [horner]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, horner, ih, pow_succ]
    rw [mul_add, add_assoc, mul_comm x (a * x ^ bs.length), mul_assoc a]

def coefficients (f : ℕ → R) : ℕ → List R
  | 0 => []
  | n + 1 => coefficients f n ++ [f n]

theorem coefficients_length (f : ℕ → R) (n : ℕ) : (coefficients f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coefficients, ih]

theorem horner_coefficients (f : ℕ → R) (x : R) (n : ℕ) :
    horner x (coefficients f n) = ∑ i ∈ Finset.range n, f i * x ^ i := by
  induction n with
  | zero => simp [coefficients, horner]
  | succ n ih =>
    rw [coefficients, horner_snoc, ih, coefficients_length, Finset.sum_range_succ]

theorem horner_eval (p : Polynomial R) (x : R) :
    horner x (coefficients p.coeff (p.natDegree + 1)) = p.eval x := by
  rw [horner_coefficients, Polynomial.eval_eq_sum_range]

variable {K Γ : Type*} [Field K] [CommGroup Γ]

/-- The finite list representation supplied to the local algorithm is the
    group algebra evaluation used in the quotient identity. -/
theorem expSum_recurrenceEval (χ : Γ →* K) (P : MonoidAlgebra (Polynomial K) Γ) (n : ℕ) :
    expSum (fun i : P.coeff.support =>
        coefficients (P.coeff i.val).coeff ((P.coeff i.val).natDegree + 1))
      (fun i => χ i.val) n = Q474.Arithmetic.recurrenceEval χ n P := by
  rw [Q474.Arithmetic.recurrence_expansion]
  simp only [expSum, horner_eval]
  exact Finset.sum_attach P.coeff.support (fun i => (P.coeff i).eval (n : K) * χ i ^ n)

end Q474.Decision
