import Mathlib

/-! A finite witness for Sections 5 and 6. The only recurrence used at index
    i requires that i itself is outside the exceptional set. -/

namespace Q476.Growth

/-- The points of the window use offsets 0 through L, the edges 0 through L-1. -/
def Window (h : ℕ → ℝ) (E : ℕ → Prop) (b T : ℝ) (L s : ℕ) : Prop :=
  (∀ j : ℕ, j ≤ L → ¬ E (s+j) ∧ T < h (s+j)) ∧
  (∀ j : ℕ, j < L → 2*b*h (s+j) < h (s+j+1))

/-- One step that does not halve the height starts a window at the next point,
    provided all L+2 points in question are high and outside E. -/
theorem window_trigger {h : ℕ → ℝ} {E : ℕ → Prop} {b T : ℝ} {L i : ℕ}
    (hb : 1 ≤ b) (hT : 0 ≤ T)
    (step : ∀ n : ℕ, ¬ E n → T < h (n+1) → h n ≤ 2*h (n+1) →
      2*b*h (n+1) < h (n+2))
    (clear : ∀ a : ℕ, a < L+2 → ¬ E (i+a) ∧ T < h (i+a))
    (start : h i ≤ 2*h (i+1)) : Window h E b T L (i+1) := by
  have edge : ∀ j : ℕ, j < L → 2*b*h (i+j+1) < h (i+j+2) := by
    intro j hj
    induction j with
    | zero => exact step i (clear 0 (by omega)).1 (clear 1 (by omega)).2 start
    | succ j ih =>
      have prev := ih (by omega)
      have pos : 0 < h (i+j+1) := hT.trans_lt (clear (j+1) (by omega)).2
      apply step (i+j.succ) (clear j.succ (by omega)).1 (clear (j.succ+1) (by omega)).2
      change h (i+j+1) ≤ 2*h (i+j+2)
      linarith only [prev, pos, mul_le_mul_of_nonneg_right hb pos.le]
  constructor
  · intro j hj
    rw [show i + 1 + j = i + (j+1) by omega]
    exact clear (j+1) (by omega)
  · intro j hj
    rw [show i + 1 + j = i + j + 1 by omega]
    exact edge j hj

end Q476.Growth
