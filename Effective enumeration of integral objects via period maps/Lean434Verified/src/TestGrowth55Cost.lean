import TestGrowthSeed55

/-! A single bound independent of the modification and of the power at which
we measure sections.  Only the choice of that power depends on the correction. -/
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 800000

def stepCost (d N : ℕ) (H : ℤ) : ℤ :=
  (d+2:ℤ) * ((d+1:ℤ) * (N+2:ℤ)^d + 1) * H

theorem stepCost_nonneg (d N : ℕ) {H : ℤ} (h : 0 ≤ H) : 0 ≤ stepCost d N H := by
  unfold stepCost
  positivity

theorem error_le {d N r t : ℕ} {H V : ℤ} (hH : 0 ≤ H) (hV : V ≤ H)
    (ht : r * (N+2)^(d+1) ≤ t) :
    (d+2:ℤ) * ((d+1:ℤ)*t*t*((((N+1:ℕ):ℤ)+1)*t)^d +
      r*((((N+1:ℕ):ℤ)+1)*t)^(d+1)) * V ≤ stepCost d N H * (t:ℤ)^(d+2) := by
  have hr : (r:ℤ) * (N+2:ℤ)^(d+1) ≤ t := by exact_mod_cast ht
  rw [show ((N+1:ℕ):ℤ)+1 = (N:ℤ)+2 by omega, mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left hV (by positivity)).trans ?_
  have hr' := mul_le_mul_of_nonneg_right hr (show 0 ≤ (t:ℤ)^(d+1) by positivity)
  rw [← mul_assoc (r:ℤ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hr' _) (by positivity)) hH).trans_eq ?_
  unfold stepCost
  ring

#print axioms error_le
#print axioms stepCost_nonneg
end Positive.Active.Deng.Growth55
