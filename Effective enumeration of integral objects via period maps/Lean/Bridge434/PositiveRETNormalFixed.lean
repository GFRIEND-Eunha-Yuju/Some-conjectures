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

theorem ret_normal_fixed (X : SchFT ℂ) [IsQuasiProjective X.π] [IsAffine X.X]
    [IrreducibleSpace X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {E G : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E] [Group G]
    (f : E → X.ratPt) (h : FinCovering f) (hf : Function.Surjective f)
    (a : G → E → E) (hc : ∀ g, Continuous (a g)) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g k x, a (g * k) x = a g (a k x))
    (hover : ∀ g x, f (a g x) = f x) (hfree : ∀ x g, a g x = x → g = 1)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ (B : SchFT ℂ) (q : B ⟶ X) (d : B.ratPt ≃ₜ E) (b : G → (B ⟶ B)),
      IsFinite q.hom ∧ (∀ x, f (d x) = q.pt x) ∧ b 1 = 𝟙 B ∧
      (∀ g k, b (g*k) = b k ≫ b g) ∧ (∀ g, b g ≫ q = q) ∧
      (∀ g x, d ((b g).pt x) = a g (d x)) ∧
      (∀ x : B.ratPt, ∀ g, (b g).pt x = x → g = 1) ∧
      Function.Injective q.hom.appTop.hom ∧
      ∀ x : Γ(B.X, ⊤), (∀ g, (b g).hom.appTop x = x) →
        ∃ y : Γ(X.X, ⊤), q.hom.appTop y = x := by
  obtain ⟨U,hs,_,hg⟩ := ret_normal_smooth_open X hn
  obtain ⟨Y,r,T,p,e,B,v,q,d,hy,hr,hl,hp,het,he,hv,hq,hpr,hvL,hd,hb⟩ :=
    ret_normal_model X U.ι hs hg f h
  obtain ⟨b,ho,hbmul,hbq,_,hact,hfr,htr⟩ :=
    ret_action_normal r p f e v q d he hv hvL hd hb a hc h1 hm hover hfree htrans
  refine ⟨B,q,d,b,hq,hb,ho,hbmul,hbq,hact,hfr,?_⟩
  apply resolve_fixed_sft p r hl v hvL q (congrArg SFT.Hom.hom hv)
    (resolve_pt_surjective r f hf p e he) b
  intro x y hxy
  apply htr
  change (v ≫ q).pt x = (v ≫ q).pt y
  rw [hv]
  exact congrArg r.pt hxy

#print axioms ret_normal_fixed
end Positive
