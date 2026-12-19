import PositiveRETClopenFamily
import PositiveRETClopenTorsor

open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_normal_affine_torsor (X : SchFT ℂ) [IsQuasiProjective X.π] [IsAffine X.X]

    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {E G : Type} [TopologicalSpace E] [T2Space E] [Group G] [Finite G]
    (f : E → X.ratPt) (h : FinCovering f) (hf : Function.Surjective f)
    (a : G → E → E) (hc : ∀ g, Continuous (a g)) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g k x, a (g * k) x = a g (a k x))
    (hover : ∀ g x, f (a g x) = f x) (hfree : ∀ x g, a g x = x → g = 1)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ (B : SchFT ℂ) (q : B ⟶ X) (e : E ≃ₜ B.ratPt),
      IsFinite q.hom ∧ Etale q.hom ∧ ∀ z, q.pt (e z) = f z := by
  obtain ⟨ι,hι,A,j,hp,ha,hi,hn',ho,hcl,cov,dis⟩ := ret_clopen_family X hn
  exact ret_clopen_torsor X A j hp ha hi hn' ho hcl cov dis
    f h hf a hc h1 hm hover hfree htrans

#print axioms ret_normal_affine_torsor
end Positive
