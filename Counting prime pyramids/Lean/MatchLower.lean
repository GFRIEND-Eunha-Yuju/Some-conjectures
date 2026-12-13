import Pair
import Base404

namespace Q404
open Real Finset
theorem lower_from_matchings {N m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (good : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Prop) [DecidableRel good]
    (D E F : ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hB : (P.map fun x => x^2).permanent ≤ exp (-(m:ℝ) * (log D + 1) + E))
    (hL : exp (-(m:ℝ)) ≤ P.permanent)
    (hgood : ∀ σ, 3*P.permanent ≤ 4*∑ τ ∈ univ.filter (good σ), ∏ i, P (τ i) i)
    (hjoin : ((univ.filter (fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) =>
      good p.1 p.2 ∧ 0 < (∏ i, P (p.1 i) i) ∧ 0 < (∏ i, P (p.2 i) i))).card : ℝ)
      ≤ Guy.A N * exp F) :
    2 * (m:ℝ) * (log D - 1) - (2*E + F + log 16) ≤ log (Guy.A N) := by
  have h := matrix_pair_bound P good _ hp hB hL hgood
  have h' : exp (-(m:ℝ)) ^ 4 ≤
      16 * ((Guy.A N:ℝ) * exp F) * exp (-(m:ℝ) * (log D + 1) + E) ^ 2 := by
    refine le_trans ?_ (le_trans h ?_)
    · have := exp_pos (-(m:ℝ))
      nlinarith [sq_nonneg (exp (-(m:ℝ)) ^ 2)]
    · gcongr
  have hz : (Guy.A N:ℝ) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul, mul_zero, zero_mul] at h'
    exact (not_le.mpr (by positivity)) h'
  have hh := log_le_log (by positivity) h'
  rw [log_pow, log_exp, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul hz (by positivity),
      log_exp, log_pow, log_exp] at hh
  push_cast at hh
  linarith
end Q404
