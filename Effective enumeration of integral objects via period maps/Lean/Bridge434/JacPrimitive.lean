import PatchEval
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
import Mathlib.Algebra.MvPolynomial.Funext

open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta
open Q478.External MvPolynomial

namespace Bridge434.Jac

variable {K : Type} [Field K] [NumberField K] {c : Coeff} {α : K}

theorem primitive_aeval (hc : c.Represents α) (x : K) :
    ∃ p : Polynomial ℚ, Polynomial.aeval α p = x := by
  obtain ⟨q, hq⟩ := hc.eval_surjective x
  exact ⟨q.val, (q.eval_eq α).symm.trans hq⟩

theorem decode_expandCoeff_val (c : Coeff) (n : ℕ) :
    decodePoly decodeRat (n+1) (expandCoeff c) =
      Polynomial.aeval (X (0 : Fin (n+1))) c.val := by
  apply MvPolynomial.funext
  intro x
  change aeval x (decodePoly decodeRat (n+1) (expandCoeff c)) =
    aeval x (Polynomial.aeval (X (0 : Fin (n+1))) c.val)
  rw [expandCoeff_eval, c.eval_eq, ← Polynomial.aeval_algHom_apply, aeval_X]

theorem decode_expandCoeff_minpoly (hc : c.Represents α) (n : ℕ) :
    decodePoly decodeRat (n+1) (expandCoeff c) =
      Polynomial.aeval (X (0 : Fin (n+1))) (minpoly ℚ α) := by
  rw [decode_expandCoeff_val, hc.1]

end Bridge434.Jac
