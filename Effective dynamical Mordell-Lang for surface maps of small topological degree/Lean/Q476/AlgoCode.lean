import Q476.AlgoDyadic
import Q476.AlgoInterval

namespace Q476.Algo

/-- Read the first factor-two enclosure and round its upper endpoint up
to a power of two. Only rational and natural number data enter the program. -/
def heightCode (a : RatInterval) (halting : ∃ n, a.upper n ≤ 2 * a.lower n) : ℕ :=
  dyadic (a.explicit halting)

theorem heightCode_spec (a : RatInterval) (halting : ∃ n, a.upper n ≤ 2 * a.lower n)
    (D : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (enclosed : a.Encloses (Real.exp ((D : ℝ) * h))) :
    (D : ℝ) * h ≤ (heightCode a halting : ℝ) * Real.log 2 ∧
      (heightCode a halting : ℝ) * Real.log 2 ≤ (D : ℝ) * h + 2 := by
  have large : 1 ≤ Real.exp ((D : ℝ) * h) := by
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (mul_nonneg (Nat.cast_nonneg D) hh)
  obtain ⟨hu, hlo, hhi⟩ := RatInterval.explicit_spec a halting enclosed large
  exact dyadic_scaled_bounds (a.explicit halting) D h hu hh hlo hhi

end Q476.Algo
