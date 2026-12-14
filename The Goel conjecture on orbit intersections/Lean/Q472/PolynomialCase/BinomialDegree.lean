import Q472.Univariate.Binomial
import Q472.PolynomialCase.Composition

/-!
The binomial parametrization fits the degree bounds used by the two
polynomial residual tests, including chains of length one.
-/

namespace Q472.PolynomialCase.BinomialDegree

open Q472.Univariate

theorem degree {r D : ℕ} (c : Fin (D + 1) → Fin r → ℚ) (i : Fin r) :
    Composition.HasDegree (fun t => Binomial.eval c t i) D := by
  refine ⟨Binomial.poly c i, ?_, fun t => (congrFun (Binomial.eval_eq c t) i).symm⟩
  unfold Binomial.poly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  unfold Q472.Spectrum.PolynomialOrbit.weight
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  exact Nat.le_of_lt_succ k.isLt

end Q472.PolynomialCase.BinomialDegree
