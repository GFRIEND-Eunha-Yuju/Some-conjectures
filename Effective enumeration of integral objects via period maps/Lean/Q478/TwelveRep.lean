import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.NormNum

namespace Q478.Twelve

theorem square_rep (x : ℚ) (h : ∃ n : ℤ, x = 2^n ∨ x = -(2^n)) :
    ∃ a : ℚ, (a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2) ∧ ∃ n : ℤ, x = a*((2:ℚ)^n)^2 := by
  obtain ⟨n, hn⟩ := h
  have htwo : (2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k + k ∨ n = 1 + (k + k) := by
    exact ⟨n / 2, by omega⟩
  rcases hk with hk | hk
  · rw [hk, zpow_add₀ htwo, ← sq] at hn
    rcases hn with hpos | hneg
    · exact ⟨1, Or.inl rfl, k, by rw [one_mul, hpos]⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), k, by rw [neg_one_mul, hneg]⟩
  · rw [hk, zpow_add₀ htwo, zpow_one, zpow_add₀ htwo, ← sq] at hn
    rcases hn with hpos | hneg
    · exact ⟨2, Or.inr (Or.inr (Or.inl rfl)), k, hpos⟩
    · exact ⟨-2, Or.inr (Or.inr (Or.inr rfl)), k, by rw [neg_mul, hneg]⟩

end Q478.Twelve
