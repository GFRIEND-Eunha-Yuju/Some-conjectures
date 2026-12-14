import Mathlib

namespace Q476.Growth

/-- Evaluate a list of rational coefficients in increasing order of degree. -/
def horner (coeff : List ℚ) (q : ℚ) : ℚ :=
  coeff.foldr (fun a y => a + q * y) 0

theorem exists_horner (p : Polynomial ℚ) :
    ∃ coeff : List ℚ, ∀ q : ℚ, horner coeff q = p.eval q := by
  by_cases hp : p = 0
  · subst p
    refine ⟨[], ?_⟩
    intro q
    change (0 : ℚ) = (0 : Polynomial ℚ).eval q
    exact Polynomial.eval_zero.symm
  · obtain ⟨coeff, evaluates⟩ := exists_horner p.divX
    refine ⟨p.coeff 0 :: coeff, ?_⟩
    intro q
    change p.coeff 0 + q * horner coeff q = p.eval q
    rw [evaluates q, add_comm]
    have identity := congrArg (Polynomial.eval q) (Polynomial.X_mul_divX_add p)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at identity
    exact identity
termination_by p.degree
decreasing_by exact Polynomial.degree_divX_lt hp

end Q476.Growth
