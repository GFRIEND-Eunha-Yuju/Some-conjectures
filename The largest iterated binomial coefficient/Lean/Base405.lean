import Mathlib
namespace Bruckman
noncomputable def H (x : ℝ) := -x * Real.log x - (1 - x) * Real.log (1 - x)
noncomputable def F (d : ℕ) (x : ℝ) := x^d * H x
def C : ℕ → ℕ → ℕ → ℕ
  | 0,n,k => n.choose k
  | d+1,n,k => (C d n k).choose k
def MaxAt (d n k : ℕ) : Prop := k ≤ n ∧ ∀ j ≤ n, C d n j ≤ C d n k
end Bruckman
