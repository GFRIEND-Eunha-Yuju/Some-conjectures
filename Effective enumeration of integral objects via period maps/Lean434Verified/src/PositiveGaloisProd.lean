import Mathlib

namespace Positive

variable {L : Type} [Field L] {k : ℕ}

noncomputable def orbitProd (O : Finset (MvPolynomial (Fin k) L)) :
    Polynomial (MvPolynomial (Fin k) L) :=
  (∏ r ∈ O, (Polynomial.X - Polynomial.C r)) - Polynomial.X ^ O.card

theorem orbitProd_zero_iff (O : Finset (MvPolynomial (Fin k) L)) (x : Fin k → L) :
    Polynomial.map (MvPolynomial.aeval x).toRingHom (orbitProd O) = 0 ↔
      ∀ r ∈ O, MvPolynomial.aeval x r = 0 := by
  classical
  simp only [orbitProd, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_pow, sub_eq_zero]
  change (∏ r ∈ O, (Polynomial.X - Polynomial.C (MvPolynomial.aeval x r))) =
    Polynomial.X ^ O.card ↔ _
  constructor
  · intro h r hr
    have he := congrArg (Polynomial.eval (MvPolynomial.aeval x r)) h
    rw [Polynomial.eval_prod, Polynomial.eval_X_pow] at he
    by_contra hn
    apply pow_ne_zero O.card hn
    rw [← he]
    apply Finset.prod_eq_zero hr
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  · intro h
    calc
      _ = ∏ _r ∈ O, (Polynomial.X : Polynomial L) := by
        apply Finset.prod_congr rfl
        intro r hr
        rw [h r hr, map_zero, sub_zero]
      _ = _ := by rw [Finset.prod_const]

#print axioms orbitProd_zero_iff
end Positive
