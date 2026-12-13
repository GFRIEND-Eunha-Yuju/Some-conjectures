import ShortBound
import ShortTail
import ShortDeriv

namespace Walsh
open Filter Topology

/-- Trees of height at most n^(2/5) have negligible mass even on the
    n^(-5/2) scale of unrooted trees. -/
theorem shortEstimate {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1)
    (hs : HasSum (fun n => r n * ρ^n) 1) :
    Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * (rLe n ⌊(n:ℝ)^(2/5:ℝ)⌋₊ * ρ^n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, ε, he, hb⟩ := short_tail r rLe rLe_nonneg rLe_le_r hr hr' hs
  apply shortBound hr hs (A := 1 + C) (by linarith) he
  intro N h x hx hx'
  refine (short_deriv N h hx).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [add_assoc]
    exact add_le_add le_rfl (hb N h x hx hx')
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (rLe_nonneg _ _) (pow_nonneg hx _)
end Walsh
