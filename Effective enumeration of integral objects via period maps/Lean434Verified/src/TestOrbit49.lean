import TestProjective48Stages
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-! # Patching ideals on a finite closed support

The centre can have a different thickness at each isolated point. A separate
power of the ideal of the point suffices; no common exponent is required. -/
open AlgebraicGeometry CategoryTheory Limits Set Topology TopologicalSpace Filter
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
namespace Positive.Whole.IsolatedCentre
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {E : Set X}

/-- Realize independent ideals in the local rings at finitely many closed points. -/
theorem patch (J : IdealFamily X) (he : E.Finite) (hc : ∀ x ∈ E, IsClosed {x})
    (ht : ∀ x ∉ E, J x = ⊤)
    (hp : ∀ x ∈ E, ∃ n : ℕ, IsLocalRing.maximalIdeal (X.Os x) ^ n ≤ J x) :
    ∃ I : X.IdealSheafData, I.stalk = J := by
  suffices h : ∀ x : X, QCAt x J from ⟨_,stalk_ofStalk h⟩
  intro x
  have he' : IsClosed (E \ {x}) := by
    rw [← biUnion_of_singleton (E \ {x})]
    exact (he.sdiff).isClosed_biUnion fun y hy ↦ hc y hy.1
  by_cases hx : x ∈ E
  · obtain ⟨n,hn⟩ := hp x hx
    let P := vanishingIdeal (⟨{x},hc x hx⟩ : Closeds X)
    have ps : (P.support : Set X) = {x} := coe_support_vanishingIdeal _
    have H : P.stalk x ≤ IsLocalRing.maximalIdeal (X.Os x) := by
      apply IsLocalRing.le_maximalIdeal
      rw [← mem_support_iff_stalk_ne_top]
      change x ∈ (P.support : Set X); rw [ps]; exact rfl
    obtain ⟨U,hu,u⟩ := AlgebraicGeometry.Scheme.IdealSheafData.exists_affine_nhds
      (he'.isOpen_compl.eventually_mem (show x ∈ (E \ {x})ᶜ from fun h ↦ h.2 rfl))
    let f := X.germOs U x hu
    let := f.toAlgebra
    have : IsLocalization (U.2.primeIdealOf ⟨x,hu⟩).asIdeal.primeCompl (X.Os x) :=
      U.2.isLocalization_stalk ⟨x,hu⟩
    have em : ((J x).comap f).map f = J x :=
      IsLocalization.map_under (U.2.primeIdealOf ⟨x,hu⟩).asIdeal.primeCompl (X.Os x) (J x)
    refine ⟨U,hu,(J x).comap f ⊔ (P ^ n).ideal U,?_⟩
    intro y hy
    rw [Ideal.map_sup,map_germOs_ideal,stalk_pow]
    by_cases e : y = x
    · subst y
      exact (congrArg (· ⊔ P.stalk x ^ n) em).trans (sup_eq_left.mpr ((pow_le_pow_left' H n).trans hn))
    · have h : y ∉ E := fun h ↦ u y hy ⟨h,e⟩
      have ytop : P.stalk y = ⊤ := by
        by_contra bad
        have mem : y ∈ (P.support : Set X) := P.mem_support_iff_stalk_ne_top.mpr bad
        rw [ps] at mem; exact e mem
      rw [ht y h,ytop,Ideal.top_pow,sup_top_eq]
  · refine ((⊤ : X.IdealSheafData).qcAt_stalk x).congr ?_
    filter_upwards [he'.isOpen_compl.eventually_mem (show x ∈ (E \ {x})ᶜ from fun h ↦ h.2 rfl)] with y hy
    rw [ht y (fun h ↦ hy ⟨h,fun e ↦ hx ((show y = x from e) ▸ h)⟩),stalk_top]

#print axioms patch
end
end Positive.Whole.IsolatedCentre
