import Mathlib

open MeasureTheory Filter Topology
namespace Walsh

/-- Weak convergence may be tested with Lipschitz functions taking values in [0,1].
The normalisation uses the oscillation bound of each test function. -/
theorem weak_iff {α : Type*} [MetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [Nonempty α] {μs : ℕ → ProbabilityMeasure α}
    {μ : ProbabilityMeasure α} :
    Tendsto μs atTop (𝓝 μ) ↔
      ∀ f : α → ℝ, (∀ p, f p ∈ Set.Icc 0 1) →
        (∃ L : ℝ, 0 ≤ L ∧ ∀ p q, |f p - f q| ≤ L * dist p q) →
        Tendsto (fun n => ∫ p, f p ∂(μs n)) atTop (𝓝 (∫ p, f p ∂μ)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  constructor
  · rintro h f hf ⟨L,hL,hfL⟩
    refine h f ⟨1, fun p q => ?_⟩ ⟨⟨L,hL⟩, ?_⟩
    · rw [Real.dist_eq, abs_le]
      have hp := hf p
      have hq := hf q
      constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]
    · exact lipschitzWith_iff_dist_le_mul.mpr fun p q => by rw [Real.dist_eq]; exact hfL p q
  · rintro h f ⟨C,hC⟩ ⟨L,hL⟩
    obtain ⟨x⟩ := ‹Nonempty α›
    let A := C+1
    let a := f x - A
    let g : α → ℝ := fun p => (f p - a) / (2*A)
    have hA : 0 < A := by
      have hh := hC x x
      rw [dist_self] at hh
      unfold A
      linarith
    have hp : 0 < 2*A := by positivity
    have hg (p : α) : g p ∈ Set.Icc 0 1 := by
      have hbound := hC p x
      rw [Real.dist_eq,abs_le] at hbound
      unfold g
      rw [Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
      unfold a A
      constructor <;> linarith [hbound.1,hbound.2]
    have hLip : ∃ M : ℝ, 0 ≤ M ∧ ∀ p q, |g p - g q| ≤ M * dist p q := by
      refine ⟨(L:ℝ)/(2*A), by positivity, fun p q => ?_⟩
      have hdist := hL.dist_le_mul p q
      rw [Real.dist_eq] at hdist
      unfold g
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hdist hp.le
    have hInt (ν : ProbabilityMeasure α) :
        (∫ p, f p ∂ν) = (2*A) * (∫ p, g p ∂ν) + a := by
      have hgc : Continuous g := (hL.continuous.sub continuous_const).div_const _
      have hi : Integrable g (ν : Measure α) :=
        Integrable.of_bound hgc.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg p).1]
          exact (hg p).2)
      have he : f = fun p => (2*A) * g p + a := by
        funext p
        unfold g
        rw [mul_div_cancel₀ _ hp.ne', sub_add_cancel]
      rw [he, integral_add (hi.const_mul _) (integrable_const _), integral_const_mul]
      simp
    simp_rw [hInt]
    exact ((h g hg hLip).const_mul _).add_const _

end Walsh

