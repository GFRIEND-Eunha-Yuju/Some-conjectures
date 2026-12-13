/-
Copyright (c) 2026 Prime Factor Oscillations contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prime Factor Oscillations contributors
-/
import Mathlib

/-! # Power decay from the complete actual count envelope

Every power below min(1,2-beta) is retained when amplification is
at most N^beta. The numerical3/5 endpoint is a specialization.
-/

set_option autoImplicit false
set_option Elab.async false

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace PrimeFactorOscillations

theorem wick_nonnegative_power_le (a b : Real) (ha : 0 <= a) (hab : a <= b) (k : Nat) : a ^ k <= b ^ k := pow_le_pow_left₀ ha hab k

theorem hamiltonian_log_power_dominated_uniform
    (C : Real) (hC : 0 < C) (H : Nat) (s : Real) (hs : 0 < s) :
    exists N0 : Nat, 256 <= N0 /\
      forall n : Nat, N0 <= n ->
        C * (Real.log (2 * (n : Real))) ^ H <= (n : Real) ^ s := by
  let D := C * (2 : Real) ^ H
  let eps := 1 / D
  have hD : 0 < D := mul_pos hC (pow_pos (by norm_num) H)
  have hEps : 0 < eps := div_pos (by norm_num) hD
  let range := Filter.eventually_atTop.mp
    ((_root_.isLittleO_log_rpow_rpow_atTop (s := s) (H : Real) hs).bound hEps)
  let x1 := range.choose
  let x0 := 256 + max 0 x1
  let N0 := max 256 (Nat.ceil x0)
  refine Exists.intro N0 (And.intro (le_max_left _ _) ?_)
  intro n hn
  have hn256 : (256 : Real) <= n := by exact_mod_cast le_trans (le_max_left 256 _) hn
  have hn0 : 0 < (n : Real) := by linarith only [hn256]
  have hnCeil : Nat.ceil x0 <= n := le_trans (le_max_right _ _) hn
  have hx : x0 <= (n : Real) := le_trans (Nat.le_ceil _) (by exact_mod_cast hnCeil)
  have hx1 : x1 <= (n : Real) := by
    have hMax := le_max_right (0 : Real) x1
    dsimp only [x0] at hx
    linarith only [hx, hMax]
  have hLog0 : 0 <= Real.log (n : Real) := Real.log_nonneg (by linarith only [hn256])
  have hLogDouble0 : 0 <= Real.log (2 * (n : Real)) :=
    Real.log_nonneg (by linarith only [hn256])
  have hLog2 : Real.log 2 <= Real.log (n : Real) :=
    Real.log_le_log (by norm_num) (by linarith only [hn256])
  have hSplit : Real.log (2 * (n : Real)) = Real.log 2 + Real.log (n : Real) :=
    Real.log_mul (by norm_num) (ne_of_gt hn0)
  have hDouble : Real.log (2 * (n : Real)) <= 2 * Real.log (n : Real) := by
    linarith only [hSplit, hLog2]
  have hPower := wick_nonnegative_power_le _ _ hLogDouble0 hDouble H
  rw [mul_pow] at hPower
  have hBound := range.choose_spec (n : Real) hx1
  simp only [Real.norm_eq_abs] at hBound
  rw [abs_of_nonneg (Real.rpow_nonneg hLog0 _),
    abs_of_nonneg (Real.rpow_nonneg (le_of_lt hn0) _)] at hBound
  have hCast : (Real.log (n : Real)) ^ (H : Real) = Real.log (n : Real) ^ H :=
    Real.rpow_natCast _ H
  rw [hCast] at hBound
  have hClear : D * eps = 1 := by dsimp only [eps]; field_simp [ne_of_gt hD]
  calc
    _ <= C * ((2 : Real) ^ H * Real.log (n : Real) ^ H) :=
      mul_le_mul_of_nonneg_left hPower (le_of_lt hC)
    _ = D * Real.log (n : Real) ^ H := by dsimp only [D]; ring
    _ <= D * (eps * (n : Real) ^ s) := mul_le_mul_of_nonneg_left hBound (le_of_lt hD)
    _ = _ := by rw [<- mul_assoc, hClear, one_mul]

end PrimeFactorOscillations
