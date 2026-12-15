import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace Q478.Arith

variable {R K : Type*} [CommRing R] [Field K]

/-- The coefficients in the extra inverse variable are listed in ascending order.
Multiplication by one redundant power makes the empty list uniform. -/
def clearMinor (d : R) : List R → R
  | [] => 0
  | a :: l => a * d ^ (l.length + 1) + clearMinor d l

def evalInverse (v : R →+* K) (t : K) : List R → K
  | [] => 0
  | a :: l => v a + t * evalInverse v t l

theorem clearMinor_eval (v : R →+* K) (d : R) (t : K)
    (ht : v d * t = 1) (l : List R) :
    v (clearMinor d l) = v d ^ l.length * evalInverse v t l := by
  induction l with
  | nil => simp [clearMinor, evalInverse]
  | cons a l ih =>
    simp only [clearMinor, evalInverse, List.length_cons, map_add, map_mul, map_pow, ih]
    rw [pow_succ]
    calc
      _ = v a * (v d ^ l.length * v d) +
          v d ^ l.length * (v d * t) * evalInverse v t l := by rw [ht, mul_one]
      _ = _ := by ring

/-- Adjoining the patch complement gives a single vanishing test over the
original affine chart. -/
theorem clearMinor_cut (v : R →+* K) (d : R) (l : List R) :
    v (d * clearMinor d l) = 0 ↔
      v d = 0 ∨ evalInverse v (v d)⁻¹ l = 0 := by
  by_cases h : v d = 0
  · simp [map_mul, h]
  · rw [map_mul, clearMinor_eval v d _ (mul_inv_cancel₀ h)]
    simp [mul_eq_zero, h, pow_ne_zero _ h]

end Q478.Arith
