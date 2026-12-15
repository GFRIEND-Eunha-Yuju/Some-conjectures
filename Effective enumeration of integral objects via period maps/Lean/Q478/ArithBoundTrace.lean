import Q478.ArithBoundLattice
import Q478.ArithBoundBasis
import Q478.ArithBoundCompanion
import Q478.ArithBoundMatrix

namespace Q478.Arith

theorem discr_le_num_of_integral_basis {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) :
    (NumberField.discr K).natAbs ≤ (Algebra.discr ℚ b).num.natAbs := by
  obtain ⟨z, hz⟩ := discr_sq_mul_of_integral_basis b hb
  have hn : z ≠ 0 := by
    intro he
    apply Algebra.discr_not_zero_of_basis ℚ b
    simp [hz, he]
  have hcast : Algebra.discr ℚ b = ((z ^ 2 * NumberField.discr K : ℤ) : ℚ) := by
    push_cast
    exact hz
  rw [hcast, Rat.num_intCast, Int.natAbs_mul]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (pow_ne_zero _ hn))

theorem discr_le_companionTraceBound {K : Type*} [Field K] [NumberField K]
    (P : PowerBasis ℚ K) (D : ℚ) (hD : D ≠ 0) (hi : IsIntegral ℤ (D • P.gen)) :
    (NumberField.discr K).natAbs ≤ companionTraceBound (minpoly ℚ P.gen) D := by
  have hb : ∀ i, IsIntegral ℤ (scaledPowerBasis P D hD i) := by
    intro i
    rw [scaledPowerBasis_apply]
    exact hi.pow _
  have heq : Algebra.discr ℚ (scaledPowerBasis P D hD) =
      companionTraceDet (minpoly ℚ P.gen) D := by
    have hfun : ⇑(scaledPowerBasis P D hD) =
        fun i : Fin P.dim => (D • P.gen) ^ i.val := funext (scaledPowerBasis_apply P D hD)
    rw [hfun, discr_scaled_eq_trace_det, leftMulMatrix_eq_companion,
      companionTraceDet_minpoly]
    rfl
  unfold companionTraceBound
  rw [← heq]
  exact discr_le_num_of_integral_basis _ hb

theorem discr_le_integral_generator_bound {K : Type*} [Field K] [NumberField K]
    (P : PowerBasis ℚ K) (hi : IsIntegral ℤ P.gen) :
    (NumberField.discr K).natAbs ≤ companionTraceBound (minpoly ℚ P.gen) 1 :=
  discr_le_companionTraceBound P 1 one_ne_zero (by simpa using hi)

end Q478.Arith
