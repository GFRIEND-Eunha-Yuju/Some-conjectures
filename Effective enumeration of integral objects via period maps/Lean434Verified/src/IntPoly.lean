import Mathlib

open Polynomial

namespace Q478.External

theorem integral_iff_rat_minpoly {E : Type} [Field E] [NumberField E] (x : E) :
    IsIntegral ℤ x ↔ ∀ i ∈ (minpoly ℚ x).support, ((minpoly ℚ x).coeff i).den = 1 := by
  constructor
  · intro hx i _
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, coeff_map]
    simp
  · intro h
    have hl : minpoly ℚ x ∈ lifts (algebraMap ℤ ℚ) := by
      rw [lifts_iff_coeff_lifts]
      intro i
      by_cases hi : (minpoly ℚ x).coeff i = 0
      · exact ⟨0, by simp [hi]⟩
      · have hd := h i (mem_support_iff.mpr hi)
        refine ⟨((minpoly ℚ x).coeff i).num, ?_⟩
        simpa [hd] using Rat.num_div_den ((minpoly ℚ x).coeff i)
    obtain ⟨q, hq, _, hm⟩ := lifts_and_degree_eq_and_monic hl
      (minpoly.monic (IsIntegral.of_finite ℚ x))
    refine ⟨q, hm, ?_⟩
    have hz : aeval x (q.map (algebraMap ℤ ℚ)) = 0 := by rw [hq, minpoly.aeval]
    rw [aeval_map_algebraMap] at hz
    exact hz

#print axioms integral_iff_rat_minpoly

end Q478.External
