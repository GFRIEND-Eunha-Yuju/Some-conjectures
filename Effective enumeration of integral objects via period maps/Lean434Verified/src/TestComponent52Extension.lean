import TestComponent52RET
import TestSplit52Basis
import TestNormal52ReturnCompare

/-! # From the return test to an extension over the smooth model
The covering is formed from germs of lifts of the specified map. Both
Riemann existence applications use the same restriction comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
variable {Y : Scheme.{0}} {T O A : SchFT ℂ}

theorem extend_of_returns {ρ : Y ⟶ Sp ℂ} [IsSFT ρ] [Smooth ρ]
    (g : T ⟶ O) (τ : A ⟶ O) [IsFinite τ.hom] [Etale τ.hom] (j : T.X ⟶ Y)
    [IsOpenImmersion j] [IsDominant j] (wj : j ≫ ρ = T.π)
    (h : Returns g τ j wj) : HasExtension g τ j := by
  obtain ⟨E,t,p,hp,e,he⟩ := Normal52.Return.comparison g τ j wj (Split52.return_basis j wj) h
  exact of_topological_extension g τ j wj p hp e he

#print axioms extend_of_returns
end Positive.Whole.Component52
end
