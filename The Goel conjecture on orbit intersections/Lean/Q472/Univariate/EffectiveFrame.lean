import Q472.Univariate.EffectiveLimit
import Q472.Arithmetic.TensorEntries

namespace Q472.Univariate.EffectiveFrame
open Q472.Arithmetic

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- Obtain the height multiplier without assuming a normal field. -/
def lower (F : Frame K) (xs : List K) : ℕ :=
  EffectiveSlope.bound (Catalog.limit (TensorEntries.table F xs)) F.n

theorem lower_spec (F : Frame K) (xs : List K) : EffectiveLimit.Lower xs (lower F xs) := by
  intro u hu hnt
  have hpos : 0 < lower F xs := Nat.mul_pos F.positive (Nat.succ_pos _)
  have h := Certificates.lower F.degree.le hnt (TensorEntries.lower_cert F (x := u) hu)
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hpos : (0 : ℝ) < (lower F xs : ℝ))).mp h

end Q472.Univariate.EffectiveFrame
