import PositiveResolveRETBase

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

theorem resolvePull_dense {Y X : SFT (Sp ℂ)} {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] (r : Y ⟶ X) (f : E → X.pt s)
    (h : FinCovering f) (D : Set (Y.pt s)) (hd : Dense D)
    (hc : IsConnected {z : resolvePull r f | z.val.1 ∈ D}) :
    ConnectedSpace (resolvePull r f) := by
  let g : resolvePull r f → Y.pt s := fun z => z.val.1
  have ho : IsOpenMap g := (resolvePull_finite r f h).covering.isOpenMap
  have hd' : Dense (g ⁻¹' D) := by
    intro x
    apply mem_closure_iff.mpr
    intro V hV hx
    obtain ⟨_,⟨z,hz,rfl⟩,hzD⟩ := hd.inter_open_nonempty (g '' V) (ho V hV) ⟨_,x,hx,rfl⟩
    exact ⟨z,hz,hzD⟩
  have hcl : IsConnected (closure (g ⁻¹' D)) := hc.closure
  rw [hd'.closure_eq] at hcl
  obtain ⟨z,_⟩ := hcl.1
  exact { isPreconnected_univ := hcl.2, toNonempty := ⟨z⟩ }

#print axioms resolvePull_dense
end Positive

