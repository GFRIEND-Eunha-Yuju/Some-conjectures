import Q476.GrowthGaussian
import Q476.GrowthComplexInterval

namespace Q476.Growth

open Filter
open scoped Topology

private def gridCoordinate (w : ℕ → ℚ) (ε : ℚ) : Q476.Algo.RatInterval :=
  ⟨fun n => w n - ε / ((n : ℚ) + 1), fun n => w n + ε / ((n : ℚ) + 1)⟩

private theorem gridCoordinate_encloses (w : ℕ → ℚ) (ε : ℚ) (x : ℝ)
    (close : ∀ n, |(w n : ℝ) - x| < ((ε / ((n : ℚ) + 1) : ℚ) : ℝ)) :
    (gridCoordinate w ε).Encloses x := by
  constructor
  · intro n
    obtain ⟨lower, upper⟩ := abs_lt.mp (close n)
    simp only [gridCoordinate, Rat.cast_sub, Rat.cast_add]
    constructor <;> linarith only [lower, upper]
  · have error : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have radius : Tendsto (fun n : ℕ => ((ε / ((n : ℚ) + 1) : ℚ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        ← mul_div_assoc, mul_one, mul_zero] using error.const_mul (ε : ℝ)
    have width := radius.add radius
    rw [add_zero] at width
    refine width.congr' (Eventually.of_forall fun n => ?_)
    simp only [gridCoordinate, Rat.cast_add, Rat.cast_sub]
    ring

/-- Rectangles of rational endpoints around the successive Gaussian approximations. -/
def gridInterval (w : ℕ → ℚ × ℚ) (ε : ℚ) : ComplexInterval :=
  ⟨gridCoordinate (fun n => (w n).1) ε, gridCoordinate (fun n => (w n).2) ε⟩

theorem gridInterval_encloses (w : ℕ → ℚ × ℚ) (ε : ℚ) (z : ℂ)
    (close : ∀ n, ‖gaussian (w n) - z‖ < ((ε / ((n : ℚ) + 1) : ℚ) : ℝ)) :
    (gridInterval w ε).Encloses z := by
  refine ⟨gridCoordinate_encloses (fun n => (w n).1) ε z.re ?_,
    gridCoordinate_encloses (fun n => (w n).2) ε z.im ?_⟩
  · intro n
    simpa [gaussian] using (Complex.abs_re_le_norm (gaussian (w n) - z)).trans_lt (close n)
  · intro n
    simpa [gaussian] using (Complex.abs_im_le_norm (gaussian (w n) - z)).trans_lt (close n)

end Q476.Growth
