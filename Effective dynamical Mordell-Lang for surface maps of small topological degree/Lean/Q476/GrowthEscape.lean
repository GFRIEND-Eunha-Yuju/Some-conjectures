import Mathlib

namespace Q476.Growth

/-- Once an entire window clears the exceptional set with strict growth,
each one-step shift does too. The recurrence is applied at the penultimate
point of the old window, before any information about the new endpoint. -/
theorem escape_window {h : ℕ → ℝ} {E : ℕ → Prop} {b T : ℝ} {L s : ℕ}
    (hb : 1 ≤ b) (hT : 0 ≤ T) (hL : 0 < L)
    (step : ∀ i : ℕ, ¬ E i → T < h (i + 1) → h i ≤ 2 * h (i + 1) →
      2 * b * h (i + 1) < h (i + 2))
    (exclude : ∀ i : ℕ, T < h i →
      (∀ j : ℕ, j < L → 2 * b * h (i + j) < h (i + j + 1)) → ¬ E (i + L))
    (safe : ∀ j : ℕ, j ≤ L → ¬ E (s + j) ∧ T < h (s + j))
    (grow : ∀ j : ℕ, j < L → 2 * b * h (s + j) < h (s + j + 1)) :
    ∀ n : ℕ, s ≤ n → ¬ E n := by
  have increasing (i : ℕ) (high : T < h i)
      (gain : 2 * b * h i < h (i + 1)) : h i < h (i + 1) := by
    have factor : 1 ≤ 2 * b := by
      rw [two_mul]
      exact hb.trans (le_add_of_nonneg_right (zero_le_one.trans hb))
    exact (le_mul_of_one_le_left (hT.trans high.le) factor).trans_lt gain
  cases L with
  | zero => exact (Nat.lt_irrefl 0 hL).elim
  | succ d =>
    have windows : ∀ n : ℕ, s ≤ n →
        (∀ j : ℕ, j ≤ d + 1 → ¬ E (n + j) ∧ T < h (n + j)) ∧
        (∀ j : ℕ, j < d + 1 → 2 * b * h (n + j) < h (n + j + 1)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact ⟨safe, grow⟩
      | succ n _ previous =>
        obtain ⟨clear, high⟩ := previous.1 d (Nat.le_succ d)
        have lastHigh : T < h (n + d + 1) := (previous.1 (d + 1) le_rfl).2
        have nextGain : 2 * b * h (n + d + 1) < h (n + d + 2) := by
          apply step (n + d) clear lastHigh
          rw [two_mul]
          exact (increasing (n + d) high (previous.2 d (Nat.lt_succ_self d))).le.trans
            (le_add_of_nonneg_right (hT.trans lastHigh.le))
        have shiftedGrowth : ∀ j : ℕ, j < d + 1 →
            2 * b * h (n + 1 + j) < h (n + 1 + j + 1) := by
          intro j hj
          rw [Nat.add_right_comm n 1 j]
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with interior | rfl
          · exact previous.2 (j + 1) (Nat.succ_lt_succ interior)
          · exact nextGain
        have shiftedSafe : ∀ j : ℕ, j ≤ d + 1 →
            ¬ E (n + 1 + j) ∧ T < h (n + 1 + j) := by
          intro j hj
          rcases lt_or_eq_of_le hj with interior | rfl
          · rw [Nat.add_right_comm n 1 j]
            exact previous.1 (j + 1) interior
          · refine ⟨exclude (n + 1) (previous.1 1 hL).2 shiftedGrowth, ?_⟩
            rw [Nat.add_right_comm n 1 (d + 1)]
            exact lastHigh.trans (increasing (n + d + 1) lastHigh nextGain)
        exact ⟨shiftedSafe, shiftedGrowth⟩
    intro n hn
    exact ((windows n hn).1 0 (Nat.zero_le _)).1

end Q476.Growth
