import PositiveRETBundle
import PositiveRETNormalAffineTorsor
open AlgebraicGeometry CategoryTheory Topology
namespace Positive
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_bundle_model (X : SchFT ℂ) [IsQuasiProjective X.π] [IsAffine X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {I Q : Type} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (Z : FiberBundleCore I X.ratPt Q)
    (he : ∀ i j x (v g : Q), Z.coordChange i j x (v * g) = Z.coordChange i j x v * g) :
    ∃ (V : SchFT ℂ) (q : V ⟶ X) (e : Z.TotalSpace ≃ₜ V.ratPt),
      IsFinite q.hom ∧ Etale q.hom ∧ Surjective q.hom ∧
      ∀ z, q.pt (e z) = Z.proj z := by
  obtain ⟨h,hf,hT,hc,h1,hm,hover,hfree,htrans⟩ := ret_bundle_data Z he
  obtain ⟨V,q,e,hq,het,hd⟩ := ret_normal_affine_torsor X hn Z.proj h hf
    (retDeck Z) hc h1 hm hover hfree htrans
  refine ⟨V,q,e,hq,het,resolve_surjective q (s := Sp.pt (RingHom.id ℂ)) ?_,hd⟩
  intro x
  obtain ⟨z,hz⟩ := hf x
  exact ⟨e z,(hd z).trans hz⟩

#print axioms ret_bundle_model
end Positive
