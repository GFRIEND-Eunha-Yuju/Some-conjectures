import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

namespace Q478.Branch

theorem branch_deriv :
    HasDerivAt (fun s : ℂ => 256 * (1 - s)^3 / s^2) (-20736) (1/4) := by
  have h : HasDerivAt (fun s : ℂ => s) 1 (1/4) := hasDerivAt_id _
  have hn : HasDerivAt (fun s : ℂ => 1 - s) (-1) (1/4) := by
    have hd := (hasDerivAt_const (1/4 : ℂ) (1 : ℂ)).sub h
    rw [zero_sub] at hd
    exact hd
  convert ((hn.pow 3).const_mul (256 : ℂ)).div (h.pow 2)
    (by norm_num : (1/4 : ℂ)^2 ≠ 0) using 1 <;> norm_num

end Q478.Branch
