import Q474.Counting
import Q474.Threshold

namespace Q474.Counting
open Finset
variable {ι ν : Type*} [DecidableEq ι]

/-- From the global deficit to a place for one designated factor.
The real remainder accounts for the local terms at deleted places, where
the mass need not be an integral multiple of the norm weight. -/
theorem isolate (I : Finset ι) (V : Finset ν) (ord : ν → ι → ℕ)
    (weight : ν → ℝ) (good : ν → Bool) (i : ι) (hi : i ∈ I)
    (hw : ∀ v ∈ V, 0 ≤ weight v) (remainder totalHeight height cost losses : ℝ)
    (hr : 0 ≤ remainder)
    (hpart : height ≤ (∑ v ∈ V, (ord v i : ℝ) * weight v) + remainder)
    (hfull : (∑ v ∈ V, ((∑ j ∈ I, ord v j : ℕ) : ℝ) * weight v) + remainder
      ≤ totalHeight + cost)
    (hglobal : totalHeight ≤
      (∑ v ∈ V, if good v = true ∧ 0 < ∑ j ∈ I, ord v j then weight v else 0) + losses)
    (hgap : 2 * (losses + cost) < height) :
    ∃ v ∈ V, good v = true ∧ ord v i = 1 ∧ ∀ j ∈ I, j ≠ i → ord v j = 0 := by
  by_contra hn
  have hz : (∑ v ∈ V, if good v = true ∧ ord v i = 1 ∧
      ∀ j ∈ I, j ≠ i → ord v j = 0 then weight v else 0) = 0 := by
    refine sum_eq_zero fun v hv => ite_eq_right ?_
    exact fun h => hn ⟨v, hv, h⟩
  have h := isolated_mass I V ord weight good hw i hi
  rw [hz] at h
  linarith only [h,hpart,hfull,hglobal,hgap,hr]

omit [DecidableEq ι] in
theorem deleted_mass_bound (I : Finset ι) (V : Finset ν) (ord : ν → ι → ℕ)
    (weight : ν → ℝ) (good : ν → Bool) (hw : ∀ v ∈ V, 0 ≤ weight v)
    (remainder totalHeight cost losses : ℝ)
    (hfull : (∑ v ∈ V, ((∑ j ∈ I, ord v j : ℕ) : ℝ) * weight v) + remainder
      ≤ totalHeight + cost)
    (hglobal : totalHeight ≤
      (∑ v ∈ V, if good v = true ∧ 0 < ∑ j ∈ I, ord v j then weight v else 0) + losses) :
    remainder ≤ losses + cost := by
  have h : (∑ v ∈ V, if good v = true ∧ 0 < ∑ j ∈ I, ord v j then weight v else 0) ≤
      ∑ v ∈ V, ((∑ j ∈ I, ord v j : ℕ) : ℝ) * weight v := by
    refine sum_le_sum fun v hv => ?_
    split_ifs with he
    · have hb : (1 : ℝ) ≤ ((∑ j ∈ I, ord v j : ℕ) : ℝ) := by exact_mod_cast he.2
      simpa using mul_le_mul_of_nonneg_right hb (hw v hv)
    · exact mul_nonneg (by positivity) (hw v hv)
  linarith only [h,hfull,hglobal]

/-- Choose integral certificates by rounding the scaled logarithmic and
constant errors up.  No real-number equality test is involved in the cut. -/
theorem gap_after_cutoff (b c n : ℕ) (hn : cutoff b c < n)
    (positiveSlope tDegree cost radicalSlope logCoeff fixedCost scale height losses : ℝ)
    (hscale : 0 < scale) (hslope : 1 ≤ scale * (positiveSlope - 2 * radicalSlope))
    (hb : scale * (tDegree + 2 * logCoeff) ≤ b)
    (hc : scale * (2 * (fixedCost + cost)) ≤ c)
    (hlower : positiveSlope * n - tDegree * Real.log n ≤ height)
    (hupper : losses ≤ radicalSlope * n + logCoeff * Real.log n + fixedCost) :
    2 * (losses + cost) < height := by
  have h := scaled_cutoff b c n hn _ _ _ scale hscale hslope hb hc
  linarith only [h,hlower,hupper]

end Q474.Counting
