import Q476.GrowthRealPolynomial
import Q476.GrowthBisection
import Q476.GrowthRationalEval

namespace Q476.Growth

/-- Choose both rational endpoints strictly inside the neighborhood on
which the polynomial sign compares its argument with the algebraic root. -/
theorem exists_real_code {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ c : RealCode, c.Represents x := by
  obtain ⟨p, comparison⟩ := local_comparison hx
  obtain ⟨a, b, between, valid⟩ := comparison.exists_Ioo_subset
  obtain ⟨lower, ha, hlo⟩ := exists_rat_btwn between.1
  obtain ⟨upper, hup, hb⟩ := exists_rat_btwn between.2
  obtain ⟨coeff, eval⟩ := exists_horner p
  refine ⟨⟨coeff, lower, upper⟩, hlo.le, hup.le, ?_⟩
  intro q hleft hright
  change lower ≤ q at hleft
  change q ≤ upper at hright
  have inside : (q : ℝ) ∈ Set.Ioo a b :=
    ⟨ha.trans_le (Rat.cast_le.mpr hleft), (Rat.cast_le.mpr hright).trans_lt hb⟩
  have sign : (p.map (algebraMap ℚ ℝ)).eval (algebraMap ℚ ℝ q) ≤ 0 ↔ (q : ℝ) ≤ x :=
    valid inside
  rw [Polynomial.eval_map_apply] at sign
  change ((p.eval q : ℚ) : ℝ) ≤ 0 ↔ (q : ℝ) ≤ x at sign
  change decide (horner coeff q ≤ 0) = true ↔ (q : ℝ) ≤ x
  rw [decide_eq_true_eq, eval]
  simpa only [Rat.cast_nonpos] using sign

end Q476.Growth
