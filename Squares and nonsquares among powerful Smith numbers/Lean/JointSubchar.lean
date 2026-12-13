import Mathlib

open ComplexConjugate

namespace Smith

theorem subchar (d : ℕ) (hd : 0 < d) :
    ∃ z : ℕ → ℂ, (∀ i, ‖z i‖ = 1) ∧ ∀ x t : ℕ,
      (∑ i ∈ Finset.range d, (z i)^x * conj ((z i)^t)) =
        if t % d = x % d then (d:ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hw : IsPrimitiveRoot w d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hu : ‖w‖ = 1 := by
    have hp : ‖w‖ ^ d = 1 := by rw [← norm_pow, hw.pow_eq_one, norm_one]
    exact (pow_left_strictMonoOn₀ hd.ne').injOn (norm_nonneg w) zero_le_one (hp.trans (one_pow d).symm)
  refine ⟨fun i => w ^ i, fun i => by simp [norm_pow, hu], ?_⟩
  intro x t
  have un : w^t * conj (w^t) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, hu]
    simp
  have he : w^x * conj (w^t) = 1 ↔ t % d = x % d := by
    rw [← show w^x = w^t ↔ w^x * conj (w^t) = 1 from by
      constructor
      · intro h
        rwa [h]
      · intro h
        exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one un) (h.trans un.symm)]
    have reduce (n : ℕ) : w^n = w^(n%d) := by
      conv => lhs; rw [← Nat.mod_add_div n d, pow_add, pow_mul, hw.pow_eq_one, one_pow, mul_one]
    rw [eq_comm, reduce t, reduce x]
    exact ⟨hw.pow_inj (Nat.mod_lt t hd) (Nat.mod_lt x hd), congrArg (fun n : ℕ => w^n)⟩
  change (∑ i ∈ Finset.range d, (w^i)^x * conj ((w^i)^t)) = _
  simp_rw [← pow_mul, Nat.mul_comm _ x, Nat.mul_comm _ t, pow_mul, map_pow, ← mul_pow]
  rw [← map_pow (starRingEnd ℂ) w t]
  split
  · next h => rw [he.mpr h]; simp
  · next h =>
      apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range d, (w^x * conj (w^t))^i) * (w^x * conj (w^t) - 1) = 0 by
        rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
          Nat.mul_comm x d, Nat.mul_comm t d, pow_mul, pow_mul, hw.pow_eq_one]
        simp)).resolve_right (sub_ne_zero.mpr (mt he.mp h))

end Smith


