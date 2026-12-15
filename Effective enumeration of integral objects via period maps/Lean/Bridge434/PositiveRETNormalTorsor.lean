import PositiveRETNormalFixed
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

theorem ret_normal_torsor (X : SchFT ℂ) [IsQuasiProjective X.π] [IsAffine X.X]
    [IrreducibleSpace X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {E G : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E] [Group G] [Finite G]
    (f : E → X.ratPt) (h : FinCovering f) (hf : Function.Surjective f)
    (a : G → E → E) (hc : ∀ g, Continuous (a g)) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g k x, a (g * k) x = a g (a k x))
    (hover : ∀ g x, f (a g x) = f x) (hfree : ∀ x g, a g x = x → g = 1)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ (B : SchFT ℂ) (q : B ⟶ X) (e : E ≃ₜ B.ratPt),
      IsFinite q.hom ∧ Etale q.hom ∧ ∀ z, q.pt (e z) = f z := by
  letI := Fintype.ofFinite G
  obtain ⟨B,q,d,b,hq,hd,ho,hbm,hbq,_,hfr,hi,hfix⟩ :=
    ret_normal_fixed X hn f h hf a hc h1 hm hover hfree htrans
  have : IsAffine B.X := isAffine_of_isAffineHom q.hom
  have het := ret_affine_criterion q b ho hbm hbq (fun g x => hfr x g) hi hfix
  refine ⟨B,q,d.symm,hq,het,fun z => ?_⟩
  rw [← hd, d.apply_symm_apply]

#print axioms ret_normal_torsor
end Positive
