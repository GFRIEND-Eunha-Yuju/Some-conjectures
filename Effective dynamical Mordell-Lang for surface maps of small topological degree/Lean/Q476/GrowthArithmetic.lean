import Mathlib

namespace Q476.Growth

/-- Equation (3) forces growth as soon as the height has failed to halve.
This applies both to starting a block and to extending one. -/
theorem growth_step {b M x y z : ℝ} (hb : 1 ≤ b) (hM : M < y) (hy : 0 < y)
    (hxy : x ≤ 2*y) (hrec : (4*b+2)*y - M ≤ z+b*x) : 2*b*y < z := by
  have hcost : b*x ≤ b*(2*y) := mul_le_mul_of_nonneg_left hxy (zero_le_one.trans hb)
  have herror : M < 2*y := by
    rw [two_mul]
    exact hM.trans_le (le_add_of_nonneg_right hy.le)
  calc
    2*b*y < (4*b+2)*y - M - b*x := by
      rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt]
      calc
        2*b*y + b*x + M < 2*b*y + b*(2*y) + 2*y :=
          add_lt_add_of_le_of_lt (add_le_add le_rfl hcost) herror
        _ = (4*b+2)*y := by ring
    _ ≤ z := sub_le_iff_le_add.mpr hrec

/-- The degree bound in (4) follows from a choice of length independent of b. -/
theorem growth_gap_of_degree {b D L : ℕ} (hb : 1 ≤ b) (hL : D + 1 < 2^L) :
    b^L * D + 1 < (2*b)^L := by
  have hpow : 0 < b^L := pow_pos (show 0 < b from hb) L
  calc
    b^L * D + 1 ≤ b^L * D + b^L := Nat.add_le_add le_rfl hpow
    _ = b^L * (D+1) := by rw [mul_add, mul_one]
    _ < b^L * 2^L := mul_lt_mul_of_pos_left hL hpow
    _ = (2*b)^L := by rw [mul_pow, mul_comm (2^L)]

/-- Preserve the full unit of slack when passing from (4) to real heights. -/
theorem growth_gap_cast {b B L : ℕ} (h : B < (2*b)^L) :
    (B : ℝ) + 1 ≤ (2*(b : ℝ))^L := by
  have hnat : B + 1 ≤ (2*b)^L := h
  exact_mod_cast hnat

/-- At the end of the block the height strictly exceeds the upper bound in (5).
No assumption about membership of the endpoint in the exceptional set is used. -/
theorem growth_endpoint {h : ℕ → ℝ} {b B C : ℝ} {L s : ℕ}
    (hb : 1 ≤ b) (hgap : B+1 ≤ (2*b)^L) (hC : C < h s) (hs : 0 < h s)
    (hg : ∀ j : ℕ, j < L → 2*b*h (s+j) < h (s+j+1)) :
    B * h s + C < h (s+L) := by
  have hfactor : 0 ≤ 2*b := mul_nonneg (by norm_num) (zero_le_one.trans hb)
  have growth : ∀ j : ℕ, j ≤ L → (2*b)^j * h s ≤ h (s+j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hj)) hfactor).trans (hg j hj).le
  calc
    B * h s + C < B * h s + h s := add_lt_add_of_le_of_lt le_rfl hC
    _ = (B+1) * h s := by rw [add_mul, one_mul]
    _ ≤ (2*b)^L * h s := mul_le_mul_of_nonneg_right hgap hs.le
    _ ≤ h (s+L) := growth L le_rfl

end Q476.Growth
