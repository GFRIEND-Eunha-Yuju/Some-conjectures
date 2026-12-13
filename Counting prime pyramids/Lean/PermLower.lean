import PermLowerExp
import PermLowerRealRootedGurvits

namespace Q404

theorem permanent_lower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) : Real.exp (-(n : ℝ)) ≤ A.permanent :=
  (factorial_lower n).trans (RealRooted.Gurvits.factorial_div_pow_le_permanent hA)

#print axioms permanent_lower
end Q404
