import Mathlib
import Q476.AlgoInterval
import Q476.GrowthSqrt

namespace Q476.Growth

private def reflectedInterval (a : Algo.RatInterval) : Algo.RatInterval :=
  ⟨fun n => -a.upper n, fun n => -a.lower n⟩

private theorem reflectedInterval_encloses {a : Algo.RatInterval} {x : ℝ}
    (ha : a.Encloses x) : (reflectedInterval a).Encloses (-x) := by
  apply Algo.RatInterval.Encloses.of_tendsto
  · intro n
    simp only [reflectedInterval, Rat.cast_neg]
    exact ⟨neg_le_neg (ha.bounds n).2, neg_le_neg (ha.bounds n).1⟩
  · simpa only [reflectedInterval, Rat.cast_neg] using ha.upper_tendsto.neg
  · simpa only [reflectedInterval, Rat.cast_neg] using ha.lower_tendsto.neg

/-- Taking the absolute value first allows the product to clip the lower
    endpoint at zero when the original interval straddles zero. -/
private def coordinateSquare (a : Algo.RatInterval) : Algo.RatInterval :=
  let magnitude := a.maximum (reflectedInterval a)
  magnitude.mul magnitude

private theorem coordinateSquare_encloses {a : Algo.RatInterval} {x : ℝ}
    (ha : a.Encloses x) : (coordinateSquare a).Encloses (x ^ 2) := by
  have magnitude : (a.maximum (reflectedInterval a)).Encloses |x| := by
    rw [abs_eq_max_neg]
    exact ha.maximum (reflectedInterval_encloses ha)
  rw [← sq_abs x, sq]
  exact magnitude.mul magnitude (abs_nonneg x) (abs_nonneg x)

/-- Rational bounds for the norm from bounds for the two coordinates. -/
def complexSize (re im : Algo.RatInterval) : Algo.RatInterval :=
  sqrtInterval ((coordinateSquare re).add (coordinateSquare im))

theorem complexSize_encloses {re im : Algo.RatInterval} {z : ℂ}
    (hr : re.Encloses z.re) (hi : im.Encloses z.im) :
    (complexSize re im).Encloses ‖z‖ := by
  rw [complexSize, Complex.norm_def]
  refine sqrtInterval_encloses ?_ (Complex.normSq_nonneg z)
  simpa only [Complex.normSq_apply, sq] using
    (coordinateSquare_encloses hr).add (coordinateSquare_encloses hi)

end Q476.Growth
