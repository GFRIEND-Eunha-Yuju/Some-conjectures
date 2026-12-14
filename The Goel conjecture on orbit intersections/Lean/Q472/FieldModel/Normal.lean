import Q472.FieldModel.Lists

/-!
The normal form of an element of the quotient field is a vector of rational
coefficients, ordered from the constant term upwards. This identifies the
semantics of the list operations with the power basis of the quotient.
-/

namespace Q472.FieldModel.Normal

noncomputable def value (p : List ℚ) {n : ℕ} (v : Fin n → ℚ) :
    AdjoinRoot (Lists.poly p) :=
  AdjoinRoot.mk _ (Lists.poly (List.ofFn v))

theorem value_eq_sum (p : List ℚ) {n : ℕ} (v : Fin n → ℚ) :
    value p v = ∑ i : Fin n, v i • AdjoinRoot.root (Lists.poly p) ^ i.val := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, List.ofFn_succ, Lists.poly_cons, map_add, map_mul, Fin.sum_univ_succ]
    change algebraMap ℚ (AdjoinRoot (Lists.poly p)) (v 0) +
      AdjoinRoot.root (Lists.poly p) * value p (fun i : Fin n => v i.succ) = _
    rw [ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Algebra.smul_def, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem bijective (p : List ℚ) (n : ℕ) [Fact (Irreducible (Lists.poly p))]
    (hd : (Lists.poly p).natDegree = n) :
    Function.Bijective (value p (n := n)) := by
  subst n
  have hne : Lists.poly p ≠ 0 := (Fact.out : Irreducible (Lists.poly p)).ne_zero
  change Function.Bijective (value p (n := (AdjoinRoot.powerBasis hne).dim))
  have h : value p (n := (AdjoinRoot.powerBasis hne).dim) =
      ⇑(AdjoinRoot.powerBasis hne).basis.equivFun.symm := by
    funext v
    obtain ⟨x, rfl⟩ := (AdjoinRoot.powerBasis hne).basis.equivFun.surjective v
    rw [LinearEquiv.symm_apply_apply, value_eq_sum]
    refine Eq.trans ?_ ((AdjoinRoot.powerBasis hne).basis.sum_repr x)
    apply Finset.sum_congr rfl
    intro i _
    rw [PowerBasis.basis_eq_pow] <;> rfl
  rw [h]
  exact (AdjoinRoot.powerBasis hne).basis.equivFun.symm.bijective

end Q472.FieldModel.Normal
