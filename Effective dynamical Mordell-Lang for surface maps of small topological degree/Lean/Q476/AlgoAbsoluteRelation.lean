import Q476.CurveAffineExactData

/-!
Planning on 2026-12-13, 23:53:48–23:58:48 UTC. Reuse the verified search
for a positive denominator and a monic integer equation. Horner evaluation
uses one multiplication per coefficient without constructing powers or
polynomials at run time. Check the explicit coefficient convention against
the Horner recursion and recover any monic polynomial from its low terms.
-/

namespace Q476.Algo.Absolute

open Polynomial

/-- Coefficients in ascending order, with the leading one omitted. -/
noncomputable def monicRelation (c : List ℤ) : Polynomial ℤ :=
  X ^ c.length + ∑ i : Fin c.length, C (c.get i) * X ^ i.val

private theorem coeff_high (c : List ℤ) (k : ℕ) (hk : c.length ≤ k) :
    (monicRelation c).coeff k = if k = c.length then 1 else 0 := by
  rw [monicRelation, coeff_add, coeff_X_pow, finsetSum_coeff]
  have vanish (i : Fin c.length) : (C (c.get i) * X ^ i.val).coeff k = 0 := by
    rw [coeff_C_mul_X_pow, ite_eq_right (ne_of_gt (i.isLt.trans_le hk))]
  rw [Finset.sum_eq_zero (fun i _ => vanish i), add_zero]

theorem monicRelation_coeff_low (c : List ℤ) (i : Fin c.length) :
    (monicRelation c).coeff i.val = c.get i := by
  rw [monicRelation, coeff_add, coeff_X_pow, ite_eq_right (ne_of_lt i.isLt), zero_add,
    finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have distinct : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    rw [coeff_C_mul_X_pow, ite_eq_right distinct]
  · simp

theorem monicRelation_degree (c : List ℤ) : (monicRelation c).natDegree = c.length := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_high c k hk.le, ite_eq_right (ne_of_gt hk)]
  · simp [coeff_high c c.length le_rfl]

theorem monicRelation_monic (c : List ℤ) : (monicRelation c).Monic := by
  change (monicRelation c).coeff (monicRelation c).natDegree = 1
  simp [monicRelation_degree, coeff_high c c.length le_rfl]

theorem monicRelation_ofFn (p : Polynomial ℤ) (hp : p.Monic) :
    monicRelation (List.ofFn fun i : Fin p.natDegree => p.coeff i.val) = p := by
  conv_rhs => rw [hp.as_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [monicRelation, List.get_ofFn, Fin.val_cast]
  rw [List.length_ofFn]

private theorem monicRelation_cons (a : ℤ) (c : List ℤ) :
    monicRelation (a :: c) = C a + X * monicRelation c := by
  change X ^ (c.length + 1) +
    (∑ i : Fin (c.length + 1), C ((a :: c).get i) * X ^ i.val) =
      C a + X * (X ^ c.length + ∑ i : Fin c.length, C (c.get i) * X ^ i.val)
  rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
  have tail :
      (∑ i : Fin c.length, C ((a :: c).get i.succ) * X ^ i.succ.val) =
        ∑ i : Fin c.length, X * (C (c.get i) * X ^ i.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change C (c.get i) * X ^ (i.val + 1) = X * (C (c.get i) * X ^ i.val)
    rw [pow_succ]
    ring
  rw [tail]
  change X ^ (c.length + 1) +
    (C a * X ^ (0 : ℕ) + ∑ i : Fin c.length, X * (C (c.get i) * X ^ i.val)) = _
  rw [pow_succ, pow_zero, mul_one]
  ring

variable {L : Type*} [Field L]

/-- The test used by the search is evaluation of the stated polynomial. -/
theorem evalWord_eq (x : L) (c : List ℤ) :
    CurveAffineExact.evalWord x c = aeval x (monicRelation c) := by
  induction c with
  | nil => simp [monicRelation]
  | cons a c ih =>
    simp [ih, monicRelation_cons]

variable [Algebra ℚ L] [DecidableEq L] [Algebra.IsAlgebraic ℚ L]

def relation (x : L) : ℕ × List ℤ := CurveAffineExact.equation x

theorem relation_spec (x : L) :
    0 < (relation x).1 ∧
      aeval (((relation x).1 : L) * x) (monicRelation (relation x).2) = 0 := by
  obtain ⟨pos, root⟩ := CurveAffineExact.equation_spec x
  rw [evalWord_eq] at root
  exact ⟨Nat.pos_of_ne_zero pos, root⟩

end Q476.Algo.Absolute
