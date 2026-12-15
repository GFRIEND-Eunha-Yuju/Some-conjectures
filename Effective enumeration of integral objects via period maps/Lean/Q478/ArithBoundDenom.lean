import Q478.ArithMinpoly

namespace Q478.Arith

def codeDenominator (l : List (ℤ × ℕ)) : ℕ :=
  (l.map fun a => max 1 a.2).prod

theorem codeDenominator_pos (l : List (ℤ × ℕ)) : 0 < codeDenominator l := by
  induction l with
  | nil => simp [codeDenominator]
  | cons a l ih =>
    exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) ih

theorem codeDenominator_clears (l : List (ℤ × ℕ)) :
    ∀ i : ℕ, ∃ z : ℤ, (decodeCoeff l).coeff i * (codeDenominator l : ℚ) = (z : ℚ) := by
  induction l with
  | nil => exact fun i => ⟨0, by simp [decodeCoeff]⟩
  | cons a l ih =>
    have hp : decodeCoeff (a :: l) =
        Polynomial.C ((a.1 : ℚ) / a.2) + Polynomial.X * decodeCoeff l := rfl
    have hd : codeDenominator (a :: l) = max 1 a.2 * codeDenominator l := rfl
    intro i
    rw [hp, hd, Nat.cast_mul, Polynomial.coeff_add]
    cases i with
    | zero =>
      by_cases h : a.2 = 0
      · exact ⟨0, by simp [h]⟩
      · refine ⟨a.1 * (codeDenominator l : ℤ), ?_⟩
        rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr h)]
        simp only [Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero,
          Int.cast_mul, Int.cast_natCast]
        rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast h)]
    | succ i =>
      obtain ⟨z, hz⟩ := ih i
      refine ⟨z * (max 1 a.2 : ℕ), ?_⟩
      simp only [Polynomial.coeff_C, Nat.succ_ne_zero, if_false,
        Polynomial.coeff_X_mul, zero_add, Int.cast_mul, Int.cast_natCast]
      rw [mul_comm ((max 1 a.2 : ℕ) : ℚ), ← mul_assoc, hz]

end Q478.Arith
