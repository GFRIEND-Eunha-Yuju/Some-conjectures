import Q472.Arithmetic.Enumerate

/-!
Reversing the coefficients produces an annihilator for the inverse.
The extra factor X also treats the convention that the inverse of zero
is zero. The resulting list uses only the original integers and zero.
-/

namespace Q472.Arithmetic.Reverse

open Enumerate

private theorem append_one (x : ℂ) (l : List ℤ) (a : ℤ) :
    horner x (l ++ [a]) = horner x l + x ^ l.length * (a : ℂ) := by
  induction l with
  | nil => simp [horner]
  | cons b l ih =>
    rw [List.cons_append, horner, ih, horner, List.length_cons, pow_succ]
    ring

theorem horner_reverse (x : ℂ) (hx : x ≠ 0) (l : List ℤ) :
    x * horner x l.reverse = x ^ l.length * horner x⁻¹ l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    rw [List.reverse_cons, append_one, List.length_reverse, List.length_cons,
      pow_succ, horner]
    linear_combination ih - x ^ l.length * horner x⁻¹ l * (mul_inv_cancel₀ hx)

theorem inverse {l : List ℤ} {z : ℂ} (hn : Enumerate.polynomial l ≠ 0)
    (hz : Enumerate.horner z l = 0) : ExactField.Certified (0 :: l.reverse) z⁻¹ := by
  refine ⟨polynomial (0 :: l.reverse), ?_, ?_, fun k hk =>
    coeff_mem _ _ (Polynomial.mem_support_iff.mp hk)⟩
  · obtain ⟨a, ha, hne⟩ := (poly_ne_zero l).mp hn
    exact (poly_ne_zero _).mpr ⟨a, List.mem_cons_of_mem _ (List.mem_reverse.mpr ha), hne⟩
  · rw [eval_eq, horner, Int.cast_zero, add_zero]
    by_cases h : z = 0
    · simp [h]
    rw [horner_reverse z⁻¹ (inv_ne_zero h), inv_inv, hz, mul_zero]

end Q472.Arithmetic.Reverse
