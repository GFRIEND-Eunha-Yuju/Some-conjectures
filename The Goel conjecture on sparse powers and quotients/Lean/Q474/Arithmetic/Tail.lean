import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial coefficients under restriction to progressions and to tails. -/

namespace Q474.Arithmetic
open Polynomial

/-- The values of a nonzero-root term on any tail determine its coefficient. -/
theorem polynomial_exponential_tail_zero {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (P : Polynomial K) (M : ℕ)
    (h : ∀ n : ℕ, M ≤ n → P.eval (n : K) * a ^ n = 0) : P = 0 := by
  have hinj : Function.Injective (fun n : ℕ => ((M + n : ℕ) : K)) := by
    intro i j hij
    exact Nat.add_left_cancel (Nat.cast_injective (R := K) hij)
  apply P.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  exact (mul_eq_zero.mp (h (M + n) (Nat.le_add_right M n))).resolve_right
    (pow_ne_zero _ ha)

/-- Restriction of a polynomial coefficient to the class w*m+r. -/
theorem polynomial_eval_progression {K : Type*} [CommSemiring K]
    (P : Polynomial K) (w m r : ℕ) :
    P.eval ((w * m + r : ℕ) : K) =
      (P.comp (C (w : K) * X + C (r : K))).eval (m : K) := by
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_mul]

/-- On a progression the new root is a^w and a^r enters the coefficient. -/
theorem polynomial_exponential_progression {K : Type*} [CommSemiring K]
    (P : Polynomial K) (a : K) (w m r : ℕ) :
    P.eval ((w * m + r : ℕ) : K) * a ^ (w * m + r) =
      (C (a ^ r) * P.comp (C (w : K) * X + C (r : K))).eval (m : K) * (a ^ w) ^ m := by
  rw [polynomial_eval_progression P w m r, pow_add, pow_mul, eval_mul, eval_C]
  ac_rfl

end Q474.Arithmetic
