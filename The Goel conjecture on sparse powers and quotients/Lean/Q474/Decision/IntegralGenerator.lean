import Q474.Decision.Coverage
import Mathlib.RingTheory.Localization.Integral

namespace Q474.Decision.FieldCode

/-- Clearing a nonzero integer denominator preserves the generated field. -/
theorem exists_integral_generator (K : Type*) [Field K] [NumberField K] :
    ∃ a : K, IsIntegral ℤ a ∧ IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨m, hint⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) a (IsIntegral.of_finite ℚ a)
  have hne : m.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.property
  have hm : (m.val : K) ≠ 0 := Int.cast_ne_zero.mpr hne
  refine ⟨(m.val : K) * a, ?_, ?_⟩
  · simpa only [Submonoid.smul_def, zsmul_eq_mul] using hint
  · apply top_unique
    rw [← ha, IntermediateField.adjoin_simple_le_iff]
    have h := div_mem (IntermediateField.mem_adjoin_simple_self ℚ ((m.val : K) * a))
      (intCast_mem (IntermediateField.adjoin ℚ ({(m.val : K) * a} : Set K)) m.val)
    simpa only [mul_div_cancel_left₀ _ hm] using h

end Q474.Decision.FieldCode
