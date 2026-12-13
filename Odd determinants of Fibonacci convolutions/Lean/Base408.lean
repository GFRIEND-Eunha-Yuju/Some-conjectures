import Mathlib
namespace Q408
noncomputable section
def T (r : ℕ) (a : ℤ → ℚ) (n : ℤ) : Matrix (Fin (2*r+1+1)) (Fin (2*r+1+1)) ℚ := Matrix.of fun i j => a (n + i.val - j.val)
def D (a : ℤ → ℚ) (n : ℤ) := a (n+2) - a (n+1) - a n
def Initial (r : ℕ) (a : ℤ → ℚ) := (∀ n : ℤ, -(r : ℤ) ≤ n → n ≤ r → a n = 0) ∧ a (r+1) = 1 ∧ a (-(r : ℤ)-1) = (-1 : ℚ)^(r+2)
end
end Q408
