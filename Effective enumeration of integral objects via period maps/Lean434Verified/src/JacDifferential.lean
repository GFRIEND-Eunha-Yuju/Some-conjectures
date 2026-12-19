import Mathlib

namespace Bridge434.Jac

open MvPolynomial KaehlerDifferential

variable {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype σ]

theorem kaehler_aeval (z : σ → A) (p : MvPolynomial σ K) :
    D K A (aeval z p) = ∑ i, aeval z (pderiv i p) • D K A (z i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hx : D K A (z j) =
        ∑ i, aeval z (pderiv i (X j : MvPolynomial σ K)) • D K A (z i) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        rw [pderiv_X_of_ne (Ne.symm hi), map_zero, zero_smul]
      · simp
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hx]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X,
      add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem kaehler_relation (z : σ → A) (p : MvPolynomial σ K) (hp : aeval z p = 0) :
    (∑ i, aeval z (pderiv i p) • D K A (z i)) = 0 := by
  rw [← kaehler_aeval, hp, map_zero]

end Bridge434.Jac
