import PositivePeriodCocycle
import PositiveRETCocycleModels
open AlgebraicGeometry CategoryTheory Topology Q478.Hodge
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem period_models {R X : SchFT ℂ} [IsAffine X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x)) (s t : R ⟶ X)
    {G D E M I : Type} [Group G] [MulAction G D]
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    [AddCommGroup M] [Module ℝ M] [TopologicalSpace (M ≃ₗ[ℝ] M)] [DiscreteTopology (M ≃ₗ[ℝ] M)]
    {U : I → Set X.ratPt} {f : I → X.ratPt → D} (F : PeriodCoord G E M U f)
    (ho : ∀ i, IsOpen (U i)) (hU : ∀ x, ∃ i, x ∈ U i)
    (hs : IsOpenMap (s.pt : R.ratPt → X.ratPt))
    (e : X.ratPt → R.ratPt) (he : Continuous e) (es : ∀ x, s.pt (e x) = x)
    (et : ∀ x, t.pt (e x) = x)
    (hf : ∀ i, chartContinuation G ((U i).domRestrict (f i)))
    (h : ∀ i j (r : R.ratPt), s.pt r ∈ U i → t.pt r ∈ U j →
      ∃ A, periodGerm F i j s.pt t.pt r A) :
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
          ∀ z, q.pt (d z) = Z.proj z := by
  have : IsQuasiProjective X.π := IsQuasiProjective.of_affine X.π
  obtain ⟨tr,c,htr,h1,hm,hc,hchange,hid,hg⟩ := period_cocycle F s.pt t.pt e ho
    (s.hom.continuous_an s.over) (t.hom.continuous_an t.over) hs he es et hf h
  exact ⟨tr,c,hg,ret_cocycle_models hn s t U ho hU tr htr h1 hm c hc hchange e es et hid⟩

#print axioms period_models
end Positive
