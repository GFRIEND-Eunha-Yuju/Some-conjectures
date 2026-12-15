import PositivePeriodModels
import PositivePeriodRawOrbit

import PositivePeriodLocalHol
import PositiveRETGoodCover
open AlgebraicGeometry CategoryTheory Q478.Hodge Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem period_connected_models {G D E I : Type} [Group G] [Countable G] [MulAction G D]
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
          ∀ z, q.pt (d z) = Z.proj z := by
  have : IsQuasiProjective X.π := IsQuasiProjective.of_affine X.π
  have hf : ∀ i, chartContinuation G ((U i).domRestrict (f i)) :=
    fun i => ret_chart_continuation_general X hnX hz (ho i) (hc i) hs (hh i)
  intro M top disc
  have hg := period_raw_orbit hz hn s t ho hs hh orbit
  have cs : Continuous (s.pt : R.ratPt → X.ratPt) := s.continuous_pt _
  have ct : Continuous (t.pt : R.ratPt → X.ratPt) := t.continuous_pt _
  obtain ⟨F⟩ := period_connected_coord (E := E) hf ho cs ct hos hot hg i₀ hchain
  refine ⟨F, period_models (M := M) hnX s t F ho hU hos e he es et hf ?_⟩
  exact fun i j r hi hj => period_connected_germ F hf ho cs ct hos hot hi hj (hg i j r hi hj)

#print axioms period_connected_models
end Positive

