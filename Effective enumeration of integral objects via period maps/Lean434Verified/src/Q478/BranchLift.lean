import Q478.BranchDeriv
import Q478.BranchModular

open Filter Topology

namespace Q478.Branch

/-- Local obstruction after choosing a period basis taking the central value to i. -/
theorem no_branch_lift (j τ : ℂ → ℂ)
    (hj : DifferentiableAt ℂ j Complex.I)
    (hinv : ∀ᶠ z in 𝓝 Complex.I, j (-1 / z) = j z)
    (hτ : DifferentiableAt ℂ τ (1 / 4))
    (hcenter : τ (1 / 4) = Complex.I) :
    ¬ (∀ᶠ s in 𝓝 (1 / 4 : ℂ), j (τ s) = 256 * (1 - s)^3 / s^2) := by
  intro heq
  have hzero : HasDerivAt j 0 (τ (1 / 4)) := by
    rw [hcenter]
    exact hasDerivAt_zero_of_modular j hj hinv
  have hcomp := hzero.comp (1 / 4 : ℂ) hτ.hasDerivAt
  have hsame : (j ∘ τ) =ᶠ[𝓝 (1 / 4 : ℂ)] (fun s => 256 * (1 - s)^3 / s^2) := heq
  have h := hcomp.unique (branch_deriv.congr_of_eventuallyEq hsame)
  norm_num at h

end Q478.Branch
