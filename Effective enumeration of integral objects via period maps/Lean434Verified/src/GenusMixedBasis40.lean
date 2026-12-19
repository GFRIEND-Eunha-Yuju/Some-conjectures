import GenusAdaptedRows40

/-! # Quotient bases from two successive systems of dual rows -/
noncomputable section
open Filter Topology Module
open OAI.NumberTheory.Transcendence.Analytic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Positive.Active.Higgs.Plucker.Transverse
variable {k b a : ℕ} {U T : Submodule ℂ (Cn k)} (R : Cn k →ₗ[ℂ] Cn b)
  (Y : Cn k →ₗ[ℂ] Cn a) (v : Fin a → Cn k)

/-- Duality is imposed on the original, not the reweighted, coordinates.
The constraints are on rows, not the individual components of the lifts. -/
theorem pair_expansion (hy : ∀ j, Y (v j) = Pi.single j 1) (u : Cn a) :
    Y (∑ j, u j • v j) = u := by
  rw [map_sum]
  simp only [map_smul,hy]
  funext i
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

theorem pair_quotient_basis (hs : T ≤ U) (hr : finrank ℂ T = b)
    (hT : ∀ z ∈ T, R z = 0 → z = 0)
    (hU : ∀ z ∈ U, R z = 0 → Y z = 0 → z = 0)
    (hv : ∀ j, v j ∈ U ∧ R (v j) = 0 ∧ Y (v j) = Pi.single j 1) :
    LinearIndependent ℂ (fun j ↦ T.mkQ (v j)) ∧
      Submodule.span ℂ (Set.range (fun j ↦ T.mkQ (v j))) = U.map T.mkQ := by
  have hr0 (u : Cn a) : R (∑ j, u j • v j) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul,(hv j).2.1,smul_zero]
  have hy := pair_expansion Y v (fun j ↦ (hv j).2.2)
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro u hu i
    have hx : ∑ j, u j • v j ∈ T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change T.mkQ _ = 0
      simpa only [map_sum,map_smul] using hu
    have hz := hT _ hx (hr0 u)
    exact congrFun ((hy u).symm.trans (by rw [hz,map_zero])) i
  · apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact ⟨_,(hv j).1,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨w,hw⟩ := (bijective_rows (R := R) hr hT).2 (R x)
      change R w.val = R x at hw
      let z := x - w.val
      let u := Y z
      have he : z - ∑ j, u j • v j = 0 := by
        apply hU
        · exact U.sub_mem (U.sub_mem hx (hs w.property))
            (U.sum_mem fun j _ ↦ U.smul_mem _ (hv j).1)
        · rw [map_sub,hr0,sub_zero]; unfold z; rw [map_sub,hw,sub_self]
        · rw [map_sub,hy,sub_self]
      have hw0 : T.mkQ w.val = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr w.property
      have eq : T.mkQ x = ∑ j, u j • T.mkQ (v j) := by
        have e := congrArg T.mkQ (sub_eq_zero.mp he)
        unfold z at e
        simpa only [map_sub,hw0,sub_zero,map_sum,map_smul] using e
      rw [eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j,rfl⟩)

end Positive.Active.Higgs.Plucker.Transverse
