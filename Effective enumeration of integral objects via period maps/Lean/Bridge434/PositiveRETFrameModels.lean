import PositiveRETQuotientModel
import PositiveRETFrameFinite
import PositiveRETFrameContinuous

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_frame_models {R X : SchFT ℂ} [IsQuasiProjective X.π] [IsAffine X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x)) (s t : R ⟶ X)
    {E G : Type} [TopologicalSpace E] [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (f : E → X.ratPt) (h : IsCoveringMap f) (hf : Function.Surjective f)
    (a : G → E → E) (ha : ∀ g, Continuous (a g)) (hover : ∀ g x, f (a g x) = f x)
    (hinj : ∀ x, Function.Injective (fun g => a g x))
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y)
    (L : R.ratPt → E → E) (hL : ∀ r x, f x = s.pt r → f (L r x) = t.pt r)
    (hc : ∀ {Y : Type} [TopologicalSpace Y] (r : Y → R.ratPt) (x : Y → E),
      Continuous r → Continuous x → (∀ y, f (x y) = s.pt (r y)) →
      Continuous (fun y => L (r y) (x y)))
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g h x, a (g * h) x = a g (a h x))
    (e : X.ratPt → R.ratPt) (es : ∀ x, s.pt (e x) = x) (et : ∀ x, t.pt (e x) = x)
    (el : ∀ x y, f y = x → L (e x) y = y) :
    ∃ (n : ℕ) (U : Fin n → Set X.ratPt) (u : ∀ i, U i → E) (H : Subgroup G)
      (C : RetFrameCoord U u s.pt t.pt a L H),
      SA.GoodCover Set.univ U ∧ (∀ i, Continuous (u i)) ∧ (∀ i x, f (u i x) = x.val) ∧
      Group.FG H ∧ (∀ i j, ContinuousOn (C.tr i j) (U i ∩ U j)) ∧
      (∀ i j, ContinuousOn (C.ar i j) (s.pt ⁻¹' U i ∩ t.pt ⁻¹' U j)) ∧
      ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (φ : H →* Q),
        ∃ (Z : FiberBundleCore (Fin n) X.ratPt Q) (V : SchFT ℂ) (q : V ⟶ X)
          (d : Z.TotalSpace ≃ₜ V.ratPt),
          Z.baseSet = U ∧ (∀ i j x v, Z.coordChange i j x v = φ (C.tr i j x) * v) ∧
          IsFinite q.hom ∧ Etale q.hom ∧ Surjective q.hom ∧
          ∀ z, q.pt (d z) = Z.proj z := by
  obtain ⟨n,U,u,H,C,hU,hu,he,hfg,ht,har⟩ :=
    ret_frame_fg s t f h hf a ha hover hinj htrans L hL hc h1 hm e es et el
  refine ⟨n,U,u,H,C,hU,hu,he,hfg,ht,har,?_⟩
  intro Q _ _ _ _ φ
  exact ret_quotient_model hn C hU hinj h1 hm ht φ

#print axioms ret_frame_models
end Positive
