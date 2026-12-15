import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VShift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Filter Topology

namespace Positive

variable {r : Type} [Fintype r]

theorem flat_qexp_map_nhds (z : r → ℂ) :
    Filter.map qexp (𝓝 z) = 𝓝 (qexp z) := by
  classical
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := Complex.two_pi_I_ne_zero
  have d : HasFDerivAt (𝕜 := ℂ) qexp (ContinuousLinearMap.pi (fun j =>
      qexp z j • (c • ContinuousLinearMap.proj j))) z :=
    hasFDerivAt_pi.mpr fun j => by
      exact ((c • ContinuousLinearMap.proj j : (r → ℂ) →L[ℂ] ℂ).hasFDerivAt).cexp (x := z)
  apply (analytic_qexp z).hasStrictFDerivAt.map_nhds_eq_of_surj
  rw [d.fderiv]
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨fun j => c⁻¹ * ((qexp z j)⁻¹ * y j), ?_⟩
  funext j
  change qexp z j * (c * (c⁻¹ * ((qexp z j)⁻¹ * y j))) = y j
  have hj : qexp z j ≠ 0 := Complex.exp_ne_zero _
  rw [mul_inv_cancel_left₀ hc, mul_inv_cancel_left₀ hj]

theorem flat_qexp_open : IsOpenMap (qexp : (r → ℂ) → r → ℂ) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  rw [← flat_qexp_map_nhds z]
  exact Filter.mem_map.mpr (mem_of_superset (hU.mem_nhds hz)
    (fun y hy => ⟨y, hy, rfl⟩))

end Positive

#print axioms Positive.flat_qexp_open
