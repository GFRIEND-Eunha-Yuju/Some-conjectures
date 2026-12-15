import PositivePeriodConnectedModels
import PositiveRETFrameAction
import PositiveRETBundleArrowLaw
open AlgebraicGeometry CategoryTheory Q478.Hodge Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem period_connected_action {G D E I : Type} [Group G] [Countable G] [MulAction G D]
    [TopologicalSpace D] [Plots D] [T2Space D] (hz : LocallyHolSeparated D)
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    {X R : SchFT ℂ} [IsAffine X.X] [IsQuasiProjective R.π]
    (hn : ∀ x : R.X, IsDomain (R.X.Os x) ∧ IsIntegrallyClosed (R.X.Os x))
    {U : I → Set X.ratPt} {f : I → X.ratPt → D}
    (s t : R ⟶ X) (hos : IsOpenMap (s.pt : R.ratPt → X.ratPt))
    (hot : IsOpenMap (t.pt : R.ratPt → X.ratPt))
    (ho : ∀ i, IsOpen (U i))
    (hs : ∀ (g : G) (z : D), HolAt (fun d : D => g • d) z)
    (hnX : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    (hc : ∀ i, IsConnected (U i)) (hU : ∀ x, ∃ i, x ∈ U i)
    (e : X.ratPt → R.ratPt) (he : Continuous e) (es : ∀ x, s.pt (e x) = x)
    (et : ∀ x, t.pt (e x) = x)
    (hh : ∀ k, ∀ y, HolAt ((U k).domRestrict (f k)) y)
    (i₀ : I)
    (hchain : ∀ i, Relation.EqvGen (fun a b => ∃ r : R.ratPt, s.pt r ∈ U a ∧ t.pt r ∈ U b) i₀ i)
    (orbit : ∀ i j (y : R.ratPt), s.pt y ∈ U i → t.pt y ∈ U j →
      ∃ g : G, g • f i (s.pt y) = f j (t.pt y)) :
    let M := ↥(centralSpace ℝ E (chartFixers G ((U i₀).domRestrict (f i₀))))
    ∀ [TopologicalSpace (M ≃ₗ[ℝ] M)] [DiscreteTopology (M ≃ₗ[ℝ] M)],
    ∃ (F : PeriodCoord G E M U f),
    ∃ (tr : I → I → X.ratPt → M ≃ₗ[ℝ] M) (c : I → I → R.ratPt → M ≃ₗ[ℝ] M),
      (∀ i j (r : R.ratPt), s.pt r ∈ U i → t.pt r ∈ U j →
        periodGerm F i j s.pt t.pt r (c i j r)) ∧
    ∃ (B : FiberBundleCore I X.ratPt (M ≃ₗ[ℝ] M)) (n : ℕ) (W : Fin n → Set X.ratPt)
      (u : ∀ i, W i → B.TotalSpace) (H : Subgroup (M ≃ₗ[ℝ] M))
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
          (∀ z, q.pt (d z) = Z.proj z) ∧
          ∀ (P : SchFT ℂ) (r : P ⟶ R) (l : P ⟶ V), l ≫ q = r ≫ s →
            ∃ b : P ⟶ V, b ≫ q = r ≫ t ∧ ∀ x : P.ratPt,
              b.pt x = d (retBundleArrow Z s.pt t.pt (fun i j y => φ (C.ar i j y))
                (r.pt x) (d.symm (l.pt x))) := by
  intro M top disc
  obtain ⟨F,tr,c,hg,B,n,W,u,H,C,hB,htr,hinj,hW,hu,hproj,hfg,hct,har,hmodel⟩ :=
    @period_connected_models G D E I _ _ _ _ _ _ hz _ _ _ _ X R _ _ hn U f
      s t hos hot ho hs hnX hc hU e he es et hh i₀
      hchain orbit top disc
  refine ⟨F,tr,c,hg,B,n,W,u,H,C,hB,htr,hinj,hW,hu,hproj,hfg,hct,har,?_⟩
  intro Q _ _ _ _ φ
  obtain ⟨Z,V,q,d,hZ,hcoord,hfin,het,hsur,hd⟩ := hmodel Q φ
  refine ⟨Z,V,q,d,hZ,hcoord,hfin,het,hsur,hd,?_⟩
  intro P r l hl
  exact ret_frame_action (s := s) (t := t) C hinj (ret_deck_laws B).2.1
    (fun y g i hi => ret_bundle_arrow_deck B s.pt t.pt c y g (u i ⟨s.pt y,hi⟩))
    har φ Z hZ hcoord q d hd r l hl

#print axioms period_connected_action
end Positive

