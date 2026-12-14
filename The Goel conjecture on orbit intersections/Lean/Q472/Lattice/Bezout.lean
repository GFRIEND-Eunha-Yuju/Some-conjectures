import Mathlib

/-!
For an integer row (a,b) of the multiplicative relation system in Q472,
the columns (u,v) and (-B,A) send that row to (g,0). The determinant
is one for every nonzero row. All coefficients use integer arithmetic.
-/

namespace Q472.Lattice.Bezout

def g (a b : ℤ) : ℤ := Int.gcd a b

def u (a b : ℤ) : ℤ := Int.gcdA a b

def v (a b : ℤ) : ℤ := Int.gcdB a b

def A (a b : ℤ) : ℤ := a / g a b

def B (a b : ℤ) : ℤ := b / g a b

theorem factor_left (a b : ℤ) : a = g a b * A a b := by
  rw [mul_comm]
  exact (Int.ediv_mul_cancel (Int.gcd_dvd_left a b)).symm

theorem factor_right (a b : ℤ) : b = g a b * B a b := by
  rw [mul_comm]
  exact (Int.ediv_mul_cancel (Int.gcd_dvd_right a b)).symm

theorem g_ne_zero (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : g a b ≠ 0 := by
  intro hz
  rcases h with ha | hb
  · apply ha
    simpa only [hz, zero_mul] using factor_left a b
  · apply hb
    simpa only [hz, zero_mul] using factor_right a b

theorem bezout (a b : ℤ) : g a b = a * u a b + b * v a b := by
  simpa only [g, u, v, mul_comm, add_comm] using Int.gcd_eq_gcd_ab a b

theorem unit (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    A a b * u a b + B a b * v a b = 1 := by
  apply mul_left_cancel₀ (g_ne_zero a b h)
  rw [mul_add, ← mul_assoc, ← mul_assoc (g a b) (B a b) (v a b),
      ← factor_left a b, ← factor_right a b, mul_one]
  exact (bezout a b).symm

end Q472.Lattice.Bezout
