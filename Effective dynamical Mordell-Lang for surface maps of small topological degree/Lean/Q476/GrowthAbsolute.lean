import Mathlib
import Q476.GrowthNorthcott

/-! The absolute projective logarithmic height over a fixed number field. -/

namespace Q476.Growth

variable {K ι : Type*} [Field K] [NumberField K] [Finite ι]

noncomputable def absoluteHeight (P : Projectivization K (ι → K)) : ℝ :=
  P.logHeight / (Height.totalWeight K : ℝ)

theorem absoluteHeight_mk {x : ι → K} (hx : x ≠ 0) :
    absoluteHeight (Projectivization.mk K x hx) =
      Height.logHeight x / (Height.totalWeight K : ℝ) := by
  rw [absoluteHeight, Projectivization.logHeight_mk]

theorem absoluteHeight_nonneg (P : Projectivization K (ι → K)) :
    0 ≤ absoluteHeight P :=
  div_nonneg (Projectivization.logHeight_nonneg P) (Nat.cast_nonneg _)

theorem absolute_northcott (t : ℝ) :
    {P : Projectivization K (ι → K) | absoluteHeight P ≤ t}.Finite := by
  have hw : (0 : ℝ) < Height.totalWeight K := by
    exact_mod_cast NumberField.totalWeight_pos K
  apply (projective_northcott (K := K) (ι := ι) (t * Height.totalWeight K)).subset
  intro P hP
  exact (div_le_iff₀ hw).mp hP

/-- In particular, this applies to a fixed projective embedding of a surface
    or of a smooth curve, on the points of the chosen number field. -/
theorem embedded_northcott {X : Type*} {embed : X → Projectivization K (ι → K)}
    (hinj : Function.Injective embed) (t : ℝ) :
    {p : X | absoluteHeight (embed p) ≤ t}.Finite :=
  (absolute_northcott (K := K) (ι := ι) t).preimage hinj.injOn

/-- Dividing by the degree of K preserves the same affine upper bound. -/
theorem absoluteHeight_affine {P Q : Projectivization K (ι → K)} {A : ℝ}
    (hA : 1 ≤ A) (bound : Q.logHeight ≤ A * (P.logHeight + 1)) :
    absoluteHeight Q ≤ A * (absoluteHeight P + 1) := by
  have hw : (0 : ℝ) < Height.totalWeight K := by
    exact_mod_cast NumberField.totalWeight_pos K
  have hw' : (1 : ℝ) ≤ Height.totalWeight K := by
    exact_mod_cast (show 1 ≤ Height.totalWeight K from NumberField.totalWeight_pos K)
  unfold absoluteHeight
  rw [div_le_iff₀ hw, mul_assoc, add_mul, div_mul_cancel₀ _ hw.ne', one_mul]
  exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw') (zero_le_one.trans hA))

end Q476.Growth
