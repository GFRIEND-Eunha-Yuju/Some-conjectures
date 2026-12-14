import Mathlib

namespace Q476.Growth

open Polynomial

private def HasDefiningPowers (K : Type) [CommRing K] [Algebra ℚ K]
    {n : ℕ} (p : Fin (n + 1) → ℚ) : Prop :=
  ∃ (θ : K) (b : Module.Basis (Fin (n + 1)) ℚ K),
    (∀ i, b i = θ ^ i.val) ∧ θ ^ (n + 1) = ∑ i, p i • b i

private theorem change_rational_action {K : Type} [CommRing K]
    {A : Algebra ℚ K} (B : Algebra ℚ K) {n : ℕ} {p : Fin (n + 1) → ℚ}
    (h : @HasDefiningPowers K _ A n p) : @HasDefiningPowers K _ B n p := by
  rw [Subsingleton.elim B A]
  exact h

/-- The coefficients of a monic irreducible relation determine a number
field with the prescribed power basis and reduction of its top power. -/
theorem exists_number_field_power_basis {n : ℕ} (p : Fin (n + 1) → ℚ)
    (hirr : Irreducible (X ^ (n + 1) - ∑ i, C (p i) * X ^ i.val)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : K)
      (b : Module.Basis (Fin (n + 1)) ℚ K),
      (∀ i, b i = θ ^ i.val) ∧ θ ^ (n + 1) = ∑ i, p i • b i := by
  let f : Polynomial ℚ := X ^ (n + 1) - ∑ i, C (p i) * X ^ i.val
  change Irreducible f at hirr
  have deg : f.natDegree = n + 1 := by
    have lower : (∑ i, C (p i) * X ^ i.val).natDegree ≤ n := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      refine (natDegree_mul_le ..).trans ?_
      rw [natDegree_C, natDegree_X_pow, zero_add]
      exact Nat.le_of_lt_succ i.isLt
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact Nat.lt_succ_of_le lower
  have powers : HasDefiningPowers (AdjoinRoot f) p := by
    let b := (AdjoinRoot.powerBasis hirr.ne_zero).basis.reindex (finCongr deg)
    have hpow (i : Fin (n + 1)) : b i = AdjoinRoot.root f ^ i.val := by
      unfold b
      rw [Module.Basis.reindex_apply]
      exact (AdjoinRoot.powerBasis hirr.ne_zero).basis_eq_pow _
    refine ⟨AdjoinRoot.root f, b, hpow, ?_⟩
    have root : aeval (AdjoinRoot.root f) (X ^ (n + 1) - ∑ i, C (p i) * X ^ i.val) = 0 := by
      change aeval (AdjoinRoot.root f) f = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, aeval_C, sub_eq_zero] at root
    simpa only [hpow, Algebra.smul_def] using root
  letI : Fact (Irreducible f) := ⟨hirr⟩
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, ?_⟩
  exact change_rational_action DivisionRing.toRatAlgebra powers

end Q476.Growth
