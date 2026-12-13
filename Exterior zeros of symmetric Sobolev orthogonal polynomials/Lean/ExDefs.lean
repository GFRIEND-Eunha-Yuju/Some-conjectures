import Mathlib

open Polynomial
namespace Q411
noncomputable section

/-- The Sobolev product for the normalized uniform measure on [-1,1]. -/
def sob (g h : ℝ) (p q : ℝ[X]) : ℝ :=
  (∫ x in (-1 : ℝ)..1, p.eval x * q.eval x) / 2 +
  g * (p.eval 1 * q.eval 1 + p.eval (-1) * q.eval (-1)) +
  h * ((derivative p).eval 1 * (derivative q).eval 1 +
       (derivative p).eval (-1) * (derivative q).eval (-1))

/-- Monic polynomial orthogonal to every polynomial of lower degree. -/
def Orth (g h : ℝ) (n : ℕ) (p : ℝ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ ∀ q : ℝ[X], q.natDegree < n → sob g h p q = 0

end
end Q411
