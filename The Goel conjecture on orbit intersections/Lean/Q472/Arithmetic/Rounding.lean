import Mathlib

/-!
Section 4. Replace real ceilings by rational upper bounds. The search
reads rational enclosures of the numerator and denominator and tests
only the sign of a rational endpoint. The input procedure must supply
these enclosures at the indicated precision.
-/

namespace Q472.Arithmetic.Rounding

def ceiling (u l : ℚ) : ℕ := ⌈u / l⌉₊ + 1

/-- This also absorbs the extra one in the index comparison constant. -/
theorem ceil_add_one_le {U L : ℝ} {u l : ℚ}
    (hu : U ≤ (u : ℝ)) (hl : (l : ℝ) ≤ L) (hpos : 0 < l) :
    ⌈U / L⌉₊ + 1 ≤ ceiling u l := by
  have hL : 0 < L := lt_of_lt_of_le (by exact_mod_cast hpos) hl
  have hq : u ≤ (⌈u / l⌉₊ : ℚ) * l := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hr : (u : ℝ) ≤ (⌈u / l⌉₊ : ℝ) * (l : ℝ) := by exact_mod_cast hq
  unfold ceiling
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hL).mpr
  exact hu.trans (hr.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)))

theorem ceil_le {U L : ℝ} {u l : ℚ}
    (hu : U ≤ (u : ℝ)) (hl : (l : ℝ) ≤ L) (hpos : 0 < l) :
    ⌈U / L⌉₊ ≤ ceiling u l :=
  (Nat.le_succ _).trans (ceil_add_one_le hu hl hpos)

theorem bounds {U L : ℝ} {u l : ℚ}
    (hu : U ≤ (u : ℝ)) (hl : (l : ℝ) ≤ L) (hpos : 0 < l) :
    U ≤ (ceiling u l : ℝ) * L := by
  have hL : 0 < L := lt_of_lt_of_le (by exact_mod_cast hpos) hl
  exact (div_le_iff₀ hL).mp (Nat.ceil_le.mp (ceil_le hu hl hpos))

/-- A known positive real eventually has a strictly positive lower endpoint. -/
theorem exists_positive {L : ℝ} (lower : ℕ → ℚ) (hL : 0 < L)
    (herr : ∀ n : ℕ, L - (lower n : ℝ) ≤ 1 / ((n : ℝ) + 1)) :
    ∃ n, 0 < lower n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hL
  have hp : 0 < (lower n : ℝ) := by linarith only [herr n, hn]
  exact ⟨n, by exact_mod_cast hp⟩

/-- The existence proof is erased. Evaluation only uses rational arithmetic. -/
def fromEnclosures (upper lower : ℕ → ℚ) (w : ∃ n, 0 < lower n) : ℕ :=
  ceiling (upper (Nat.find w)) (lower (Nat.find w))

theorem fromEnclosures_spec {U L : ℝ} (upper lower : ℕ → ℚ)
    (hu : ∀ n, U ≤ (upper n : ℝ)) (hl : ∀ n, (lower n : ℝ) ≤ L)
    (w : ∃ n, 0 < lower n) :
    ⌈U / L⌉₊ + 1 ≤ fromEnclosures upper lower w :=
  ceil_add_one_le (hu (Nat.find w)) (hl (Nat.find w)) (Nat.find_spec w)

end Q472.Arithmetic.Rounding
