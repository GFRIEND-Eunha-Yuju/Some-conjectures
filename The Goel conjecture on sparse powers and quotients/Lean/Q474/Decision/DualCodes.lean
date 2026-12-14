import Q474.Decision.Synthetic
import Q474.Decision.TraceCoordinates
import Q474.Decision.ZeroTest

/-! The quotient produced by synthetic division is the numerator polynomial
for the trace dual. Evaluating it at the generator gives the common denominator. -/
namespace Q474.Decision.FieldCode

open Polynomial

variable {K : Type*} [Field K]

noncomputable def listPolynomial : List K → K[X]
  | [] => 0
  | c :: cs => C c + X * listPolynomial cs

theorem listPolynomial_eval (a : K) (cs : List K) :
    (listPolynomial cs).eval a = Q474.Decision.horner a cs := by
  induction cs with
  | nil => simp [listPolynomial, Q474.Decision.horner]
  | cons c cs ih =>
    rw [listPolynomial, eval_add, eval_C, eval_mul, eval_X, ih]
    rfl

theorem listPolynomial_coeff (cs : List K) (i : ℕ) (h : i < cs.length) :
    (listPolynomial cs).coeff i = cs[i] := by
  induction cs generalizing i with
  | nil => simp at h
  | cons c cs ih =>
    rw [listPolynomial, coeff_add]
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_C, ite_eq_right (Nat.succ_ne_zero i), zero_add, coeff_X_mul]
      exact ih i (Nat.lt_of_succ_lt_succ h)

section
variable [CharZero K]

theorem synthetic_identity (a : K) (rel : List Rational.Code) :
    X ^ rel.length - (coordinatePoly (rel.map Rational.decode)).map (algebraMap ℚ K) =
      C (syntheticValues a rel).1 +
      (X - C a) * listPolynomial (syntheticValues a rel).2 := by
  induction rel with
  | nil => simp [coordinatePoly, syntheticValues, listPolynomial]
  | cons c rel ih =>
    have hstep : syntheticValues a (c :: rel) =
        (a * (syntheticValues a rel).1 - (Rational.decode c : K),
          (syntheticValues a rel).1 :: (syntheticValues a rel).2) := rfl
    rw [List.length_cons, pow_succ', List.map_cons, coordinatePoly,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, hstep]
    simp only [listPolynomial, _root_.map_sub, _root_.map_mul]
    change X * X ^ rel.length - (C (Rational.decode c : K) +
      X * (coordinatePoly (rel.map Rational.decode)).map (algebraMap ℚ K)) = _
    calc
      _ = X * (X ^ rel.length -
          (coordinatePoly (rel.map Rational.decode)).map (algebraMap ℚ K)) -
          C (Rational.decode c : K) := by ring
      _ = _ := by rw [ih]; ring

end

variable [NumberField K] {a : K} {rel : List Rational.Code}

theorem relation_minpoly (hr : Rational.Relation a rel) :
    X ^ rel.length - coordinatePoly (rel.map Rational.decode) = minpoly ℚ a := by
  have hi := IsIntegral.of_finite ℚ a
  have hdeg : (coordinatePoly (rel.map Rational.decode)).natDegree < rel.length := by
    have hn : 0 < rel.length := hr.1.symm ▸ minpoly.natDegree_pos hi
    cases rel with
    | nil => exact (Nat.lt_irrefl 0 hn).elim
    | cons c l =>
      rw [List.map_cons, List.length_cons]
      simpa only [List.length_map] using
        Nat.lt_succ_of_le (coordinatePoly_natDegree (Rational.decode c) (l.map Rational.decode))
  have hz : aeval a (X ^ rel.length - coordinatePoly (rel.map Rational.decode)) = 0 := by
    rw [_root_.map_sub, _root_.map_pow, aeval_X, aeval_coordinatePoly, hr.2]
    simp only [Rational.eval, List.map_map, Function.comp_def, sub_self]
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
    (monic_X_pow_sub (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)))
    (minpoly.dvd ℚ a hz) ?_
  refine (natDegree_sub_le _ _).trans (max_le ?_ (hdeg.le.trans hr.1.le))
  rw [natDegree_X_pow, hr.1]

theorem synthetic_quotient (hr : Rational.Relation a rel) :
    listPolynomial (syntheticValues a rel).2 = minpolyDiv ℚ a := by
  have h := synthetic_identity a rel
  have hm : (minpoly ℚ a).map (algebraMap ℚ K) =
      C (syntheticValues a rel).1 + (X - C a) * listPolynomial (syntheticValues a rel).2 := by
    rw [← relation_minpoly hr, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    exact h
  have hz : (syntheticValues a rel).1 = 0 := by
    have he := congrArg (Polynomial.eval a) hm
    simpa [eval_map_algebraMap, minpoly.aeval] using he.symm
  rw [hz, _root_.map_zero, zero_add, mul_comm] at hm
  apply mul_right_cancel₀ (X_sub_C_ne_zero a)
  exact hm.symm.trans (minpolyDiv_spec ℚ a).symm

/-- The code list is ordered by the index in the power basis. -/
theorem dualCodes_correct (hr : Rational.Relation a rel)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) :
    List.Forall₂ (Represents a) (dualCodes rel) (List.ofFn (traceDualPower a hgen)) := by
  have he : (syntheticValues a rel).2.map
      (fun c => c / Q474.Decision.horner a (syntheticValues a rel).2) =
      List.ofFn (traceDualPower a hgen) := by
    apply List.ext_getElem
    · rw [List.length_map, syntheticValues_length, List.length_ofFn, hr.1]
    · intro i hi hj
      rw [List.getElem_map, List.getElem_ofFn, traceDualPower_eq]
      have hi' : i < (syntheticValues a rel).2.length := by simpa only [List.length_map] using hi
      rw [← listPolynomial_coeff _ i hi', ← listPolynomial_eval, synthetic_quotient hr,
        eval_minpolyDiv_self]
  rw [← he]
  exact dualCodes_values a rel

end Q474.Decision.FieldCode
