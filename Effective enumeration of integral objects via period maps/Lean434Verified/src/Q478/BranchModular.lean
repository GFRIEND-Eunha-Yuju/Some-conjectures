import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

open scoped Topology

namespace Q478.Branch

/-- The fixed-point computation uses only local modular invariance.
Holomorphy and invariance of the classical modular function are separate inputs. -/
theorem hasDerivAt_zero_of_modular (j : ℂ → ℂ)
    (hj : DifferentiableAt ℂ j Complex.I)
    (hinv : ∀ᶠ z in 𝓝 Complex.I, j (-1 / z) = j z) :
    HasDerivAt j 0 Complex.I := by
  have hfix : (-1 : ℂ) / Complex.I = Complex.I :=
    (div_eq_iff Complex.I_ne_zero).2 Complex.I_mul_I.symm
  have hS : HasDerivAt (fun z : ℂ => -1 / z) (-1) Complex.I := by
    have h := (hasDerivAt_const Complex.I (-1 : ℂ)).div
      (hasDerivAt_id' Complex.I) Complex.I_ne_zero
    simp [Complex.I_sq] at h
    exact h
  have houter : HasDerivAt j (deriv j Complex.I) (-1 / Complex.I) := by
    rw [hfix]
    exact hj.hasDerivAt
  have hcomp : HasDerivAt j (deriv j Complex.I * (-1)) Complex.I :=
    (houter.comp Complex.I hS).congr_of_eventuallyEq
      (show j =ᶠ[𝓝 Complex.I] (j ∘ fun z : ℂ => -1 / z) from
        hinv.mono fun _ hz => hz.symm)
  have heq := hj.hasDerivAt.unique hcomp
  have hz : deriv j Complex.I = 0 := by
    linear_combination heq / 2
  exact hz ▸ hj.hasDerivAt

end Q478.Branch
