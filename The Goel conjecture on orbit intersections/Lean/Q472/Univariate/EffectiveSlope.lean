import Q472.Arithmetic.Entries

/-!
The same integer table suffices for all non-torsion quotients on a
progression. Include each quotient in the input list before computing
the common multiplier used by Univariate.Bound.zero_le.
-/

namespace Q472.Univariate.EffectiveSlope

open Q472.Arithmetic

/-- The degree bound accounts for the normalization of the logarithmic height. -/
def bound (m w : ℕ) : ℕ := Certificates.reciprocalLimit m w

theorem one_le {K : Type*} [Field K] [_root_.NumberField K] [DecidableEq K] [Normal ℚ K]
    (autos : List (K →ₐ[ℚ] K)) (hτ : ∀ τ, τ ∈ autos) (xs : List K)
    (w : ℕ) (hw : Module.finrank ℚ K ≤ w) (u : Kˣ) (hu : (u : K) ∈ xs)
    (hnt : ¬ IsOfFinOrder u) :
    1 ≤ (bound (Catalog.limit (Entries.table autos xs)) w : ℝ) *
      Q472.Height.NumberField.height u := by
  have hwpos : 0 < w := lt_of_lt_of_le Module.finrank_pos hw
  have hpos : 0 < bound (Catalog.limit (Entries.table autos xs)) w :=
    Nat.mul_pos hwpos (Nat.succ_pos _)
  have hlower := Certificates.lower hw hnt (Entries.lower_cert hτ (x := u) hu)
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hpos : (0 : ℝ) <
    (bound (Catalog.limit (Entries.table autos xs)) w : ℝ))).mp hlower

end Q472.Univariate.EffectiveSlope
