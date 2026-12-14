import Mathlib
import Q473.Limit.PadicAction

/-! Exact order at a finite level forces every integral lift to be primitive. -/

namespace Q473.DepthBridge

open Q473.Limit

variable (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N]

/-- If all coordinates vanish modulo p, then multiplication by p^m
annihilates the reduction modulo p^(m+1). -/
theorem nsmul_reduction_eq_zero_of_reduction_one_eq_zero (m : ℕ)
    (x : ↥(padicLattice p N)) (hx : padicReduction p N 1 x = 0) :
    (p ^ m) • padicReduction p N (m + 1) x = 0 := by
  funext i
  have hz : PadicInt.toZModPow 1 ((padicLatticeEquiv p N).symm x i) = 0 :=
    congrFun hx i
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one] at hz
  obtain ⟨t, ht⟩ := hz
  change (p ^ m) • PadicInt.toZModPow (m + 1) ((padicLatticeEquiv p N).symm x i) = 0
  rw [← map_nsmul, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  refine ⟨t, ?_⟩
  rw [ht, nsmul_eq_mul, Nat.cast_pow, pow_succ, mul_assoc]

/-- An element of exact order p^n, n positive, admits a primitive Tate lift. -/
theorem exists_primitive_lift {n : ℕ} (hn : 0 < n) (v : N → ZMod (p ^ n))
    (hv : addOrderOf v = p ^ n) :
    ∃ x : ↥(padicLattice p N), padicReduction p N n x = v ∧
      padicReduction p N 1 x ≠ 0 := by
  obtain ⟨x, hx⟩ := padicReduction_surjective p N n v
  refine ⟨x, hx, ?_⟩
  intro hzero
  cases n with
  | zero => exact (lt_irrefl 0) hn
  | succ m =>
    have hkill : (p ^ m) • v = 0 := by
      rw [← hx]
      exact nsmul_reduction_eq_zero_of_reduction_one_eq_zero p N m x hzero
    have hdiv : addOrderOf v ∣ p ^ m := by
      rwa [addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [hv] at hdiv
    have hp := (Fact.out : p.Prime)
    have hlt : p ^ m < p ^ (m + 1) := by
      rw [pow_succ]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos m)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (pow_pos hp.pos m) hdiv)

end Q473.DepthBridge
