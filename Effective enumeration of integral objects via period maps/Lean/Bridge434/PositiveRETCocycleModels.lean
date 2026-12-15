import PositiveRETBundleTransport
import PositiveRETFrameModels

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_cocycle_models {R X : SchFT ℂ} [IsQuasiProjective X.π] [IsAffine X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x)) (s t : R ⟶ X)
    {I G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (U : I → Set X.ratPt) (ho : ∀ i, IsOpen (U i)) (hU : ∀ x, ∃ i, x ∈ U i)
    (tr : I → I → X.ratPt → G) (htr : ∀ i j, ContinuousOn (tr i j) (U i ∩ U j))
    (h1 : ∀ i x, x ∈ U i → tr i i x = 1)
    (hm : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → tr j k x * tr i j x = tr i k x)
    (c : I → I → R.ratPt → G)
    (hc : ∀ i j, ContinuousOn (c i j) (s.pt ⁻¹' U i ∩ t.pt ⁻¹' U j))
    (hchange : ∀ i j i' j' r, s.pt r ∈ U i → t.pt r ∈ U j → s.pt r ∈ U i' → t.pt r ∈ U j' →
      c i' j' r * tr i i' (s.pt r) = tr j j' (t.pt r) * c i j r)
    (e : X.ratPt → R.ratPt) (es : ∀ x, s.pt (e x) = x) (et : ∀ x, t.pt (e x) = x)
    (hid : ∀ i x, x ∈ U i → c i i (e x) = 1) :
    ∃ (B : FiberBundleCore I X.ratPt G) (n : ℕ) (W : Fin n → Set X.ratPt)
      (u : ∀ i, W i → B.TotalSpace) (H : Subgroup G)
      (C : RetFrameCoord W u s.pt t.pt (retDeck B) (retBundleArrow B s.pt t.pt c) H),
      B.baseSet = U ∧ (∀ i j x v, B.coordChange i j x v = tr i j x * v) ∧
      (∀ z, Function.Injective (fun g => retDeck B g z)) ∧
      SA.GoodCover Set.univ W ∧ (∀ i, Continuous (u i)) ∧ (∀ i x, B.proj (u i x) = x.val) ∧
      Group.FG H ∧ (∀ i j, ContinuousOn (C.tr i j) (W i ∩ W j)) ∧
      (∀ i j, ContinuousOn (C.ar i j) (s.pt ⁻¹' W i ∩ t.pt ⁻¹' W j)) ∧
      ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (φ : H →* Q),
        ∃ (Z : FiberBundleCore (Fin n) X.ratPt Q) (V : SchFT ℂ) (q : V ⟶ X)
          (d : Z.TotalSpace ≃ₜ V.ratPt),
          Z.baseSet = W ∧ (∀ i j x v, Z.coordChange i j x v = φ (C.tr i j x) * v) ∧
          IsFinite q.hom ∧ Etale q.hom ∧ Surjective q.hom ∧
          ∀ z, q.pt (d z) = Z.proj z := by
  obtain ⟨B,hB,hcoord,h,hf,ha,hover,hinj,htrans,hL,hcont,hone,hmul,hel,_⟩ :=
    ret_bundle_transport U ho hU tr htr h1 hm s.pt t.pt c
      (s.hom.continuous_an s.over) (t.hom.continuous_an t.over) hc hchange e es et hid
  obtain ⟨n,W,u,H,C,hmodels⟩ :=
    ret_frame_models hn s t B.proj h hf (retDeck B) ha hover hinj htrans
      (retBundleArrow B s.pt t.pt c) hL hcont hone hmul e es et hel
  exact ⟨B,n,W,u,H,C,hB,hcoord,hinj,hmodels⟩

#print axioms ret_cocycle_models
end Positive
