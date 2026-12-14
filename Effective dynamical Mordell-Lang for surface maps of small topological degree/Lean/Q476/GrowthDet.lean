import Mathlib

namespace Q476.Growth

/-- Mathlib's Leibniz formula is executable for integer matrices indexed by `Fin n`. -/
def integerDet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  A.det

theorem integerDet_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    integerDet A = A.det := rfl

end Q476.Growth
