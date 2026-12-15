import PositiveRETNormalTorsor
import PositiveRETNormalConnected
import PositiveRETComponent
import PositiveResolveRETSigma
import PositiveRETAffineCriterion
import PositiveRETNormalModel
import PositiveRETNormalOpen
import PositiveRETActionNormal
import PositiveResolveRETSurj
open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_affine_torsor (X : SchFT ℂ) [IsQuasiProjective X.π] [IsAffine X.X]
    [IrreducibleSpace X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {E G : Type} [TopologicalSpace E] [T2Space E] [Group G] [Finite G]
    (f : E → X.ratPt) (h : FinCovering f) (hf : Function.Surjective f)
    (a : G → E → E) (hc : ∀ g, Continuous (a g)) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g k x, a (g * k) x = a g (a k x))
    (hover : ∀ g x, f (a g x) = f x) (hfree : ∀ x g, a g x = x → g = 1)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ (B : SchFT ℂ) (q : B ⟶ X) (e : E ≃ₜ B.ratPt),
      IsFinite q.hom ∧ Etale q.hom ∧ ∀ z, q.pt (e z) = f z := by
  have : ConnectedSpace X.ratPt := ret_ratPt_connected X
  have : LocallyPathConnectedSpace X.ratPt := ret_normal_locallyPathConnected X hn
  obtain ⟨x,_⟩ := hf (Classical.arbitrary X.ratPt)
  obtain ⟨ho,hcvr,hs⟩ := ret_component_cover f h x
  obtain ⟨H,b,_,_,hbc,hbo,hbm,hbf,hbfr,hbt⟩ :=
    ret_component_stab f x a hc h1 hm hover hfree htrans
  obtain ⟨I,hI,r,d,_,hd⟩ := ret_component_sigma f x a hc h1 hm hover htrans ho hs
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let l : connectedComponent x → X.ratPt := fun z => f z.val
  have model := ret_normal_torsor X hn l hcvr hs b hbc hbo hbm hbf hbfr hbt
  obtain ⟨B,q,e,hq,het,he⟩ := resolveRETSigma (fun _ : I => l) (fun _ => model)
  refine ⟨B,q,d.symm.trans e,hq,het,fun z => ?_⟩
  change q.pt (e (d.symm z)) = f z
  rw [he]
  exact (hd (d.symm z)).symm.trans (congrArg f (d.apply_symm_apply z))

#print axioms ret_affine_torsor
end Positive
