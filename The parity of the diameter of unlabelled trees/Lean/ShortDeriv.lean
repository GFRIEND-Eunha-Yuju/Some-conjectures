import TreeBase
import ShortTriangle

namespace Walsh

theorem short_deriv (N h : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    D N (fun n => rLe n (h+1)) x ≤ S N (fun n => rLe n (h+1)) x *
      (1 + ∑ k ∈ Finset.range (N-1),
        (∑ d ∈ (k+1).divisors, (d:ℝ) * rLe d h) * x^(k+1)) := by
  exact short_deriv_aux N (fun n => rLe n (h+1))
    (fun k => ∑ d ∈ (k+1).divisors, (d:ℝ) * rLe d h) hx
    (fun n => rLe_nonneg n (h+1))
    (fun _ => Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg d) (rLe_nonneg d h))
    (fun n => rLe_rec n h)

end Walsh
