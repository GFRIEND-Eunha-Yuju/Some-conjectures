/-
Copyright (c) 2026 Prime Factor Oscillations contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prime Factor Oscillations contributors
-/
import Mathlib
namespace PrimeFactorOscillations.LPF
noncomputable def lpfPhase (beta : Real) (n : Nat) : Complex :=
  Complex.exp (((beta * (n : Real) : Real) : Complex) * Complex.I)

theorem norm_lpfPhase (beta : Real) (n : Nat) : norm (lpfPhase beta n) = 1 := by
  simp [lpfPhase, Complex.norm_exp, Complex.mul_re]

theorem norm_lpfPhase_succ_sub_le (beta : Real) (n : Nat) (hBeta : abs beta <= 1) :
    norm (lpfPhase beta (n + 1) - lpfPhase beta n) <= 2 * abs beta := by
  have hStep : lpfPhase beta (n + 1) =
      lpfPhase beta n * Complex.exp ((beta : Complex) * Complex.I) := by
    unfold lpfPhase
    rw [<- Complex.exp_add]
    congr 1
    push_cast
    ring
  have hNorm : norm ((beta : Complex) * Complex.I) <= 1 := by
    simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      using hBeta
  have hExp := Complex.norm_exp_sub_one_le hNorm
  rw [hStep, <- mul_sub_one, norm_mul, norm_lpfPhase, one_mul]
  simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using hExp


end PrimeFactorOscillations.LPF
