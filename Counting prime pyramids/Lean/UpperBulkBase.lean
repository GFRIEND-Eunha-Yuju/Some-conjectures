import Mathlib
noncomputable section
namespace Q404
def reserve (N : ℕ) : ℕ := ⌊(N:ℝ) / Real.log N ^ 4⌋₊
def bulk (N : ℕ) := N/2 - reserve N
def adj (N : ℕ) (i j : Fin (bulk N)) : ℕ :=
  if Nat.Prime (2*(reserve N+i.val)+2*(reserve N+j.val)+3) then 1 else 0
def avg (N : ℕ) : ℝ := (∑ i : Fin (bulk N), ∑ j, (adj N i j : ℝ)) / bulk N

lemma adj_symm (N : ℕ) (i j : Fin (bulk N)) : adj N i j = adj N j i := by
  unfold adj
  rw [add_comm (2*_) (2*_)]
end Q404
