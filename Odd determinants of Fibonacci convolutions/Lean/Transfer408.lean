import Base408
open Matrix
namespace Q408
theorem translate {M : Type} [Monoid M] (f : ℤ → M) (s t : M)
    (hs : ∀ n : ℤ, s * f n = f (n+1)) (hc : ∀ x y : M, s*x = s*y → x=y)
    (ht : f 0 * t = 1) (n k : ℤ) : f n * t * f k = f (n+k) := by
  induction n using Int.induction_on with
  | zero => rw [ht, one_mul, zero_add]
  | succ i ih =>
    rw [← hs, mul_assoc s, mul_assoc s, ih, hs]
    congr 1
    omega
  | pred i ih =>
    apply hc
    rw [← mul_assoc, ← mul_assoc, hs, hs, sub_add_cancel, ih]
    congr 1
    omega

theorem detShift (f : ℤ → ℚ) (s : ℚ) (hs : ∀ n : ℤ, s * f n = f (n+1))
    (hu : s ≠ 0) (h0 : f 0 = s) (n : ℤ) : f n = s^(n+1) := by
  induction n using Int.induction_on with
  | zero => simp [h0]
  | succ i ih => rw [← hs, ih, zpow_add₀ hu (↑i + 1) 1, zpow_one, mul_comm]
  | pred i ih =>
    apply mul_left_cancel₀ hu
    rw [hs, sub_add_cancel, ih, zpow_add₀ hu _ 1, zpow_one, mul_comm]
end Q408
