import Base

namespace Cz

-- Evaluate only the listed shifts of each witness. Kernel reduction verifies cardinalities.
set_option maxHeartbeats 2000000 in
theorem cert14 : ∃ B : Finset ℤ, B.card = 14 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 14 → r B k ≥ 5 := by
  refine ⟨{0, 6, 7, 8, 9, 10, 11, 14, 16, 19, 20, 21, 22, 23}, by decide +kernel, ?_⟩
  intro k h h'
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem cert22 : ∃ B : Finset ℤ, B.card = 22 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 22 → r B k ≥ 8 := by
  refine ⟨{1, 6, 7, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 35, 36, 37, 38, 39, 40, 41}, by decide +kernel, ?_⟩
  intro k h h'
  interval_cases k <;> decide +kernel

end Cz
