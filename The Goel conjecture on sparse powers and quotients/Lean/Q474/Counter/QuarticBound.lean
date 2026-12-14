import Q474.Counter.VariableBound
import Q474.Counter.QuarticApplication
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/-! The power sums of all four roots of X⁴ + X + 1. -/

open Polynomial
namespace Q474.Counter

set_option synthInstance.maxSize 1800 in
set_option maxHeartbeats 1800000 in
theorem quartic_variable_bound :
    ∃ M : ℕ, (∀ n, M ≤ n → HasSimplePrime (quarticTerm n)) ∧
      ∀ n, n ∈ powerIndices quarticTerm M ↔ IsPerfectPower (quarticTerm n) := by
  let K := (X ^ 4 + X + 1 : ℚ[X]).SplittingField
  letI : NumberField K := NumberField.of_module_finite ℚ K
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact variable_recurrence_bound quartic_irreducible quartic_degree_gt_one
    (quartic_nondegenerate φ.toRingHom) quarticTerm ⟨0, by decide⟩ quartic_recurrence

end Q474.Counter
