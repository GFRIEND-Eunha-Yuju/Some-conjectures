import PositivePeriodModels
import PositivePeriodOrbit

import PositivePeriodLocalHol
import PositiveRETGoodCover
open AlgebraicGeometry CategoryTheory Q478.Hodge Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem period_hol_models {G D E M I : Type} [Group G] [Countable G] [MulAction G D]
    [TopologicalSpace D] [Plots D] [T2Space D] (hz : LocallyHolSeparated D)
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    [AddCommGroup M] [Module ℝ M]
    {X R : SchFT ℂ} [IsAffine X.X] [IrreducibleSpace X.X] [IsQuasiProjective R.π] [IrreducibleSpace R.X]
    (hn : ∀ x : R.X, IsDomain (R.X.Os x) ∧ IsIntegrallyClosed (R.X.Os x))
    {U : I → Set X.ratPt} {f : I → X.ratPt → D} (B : PeriodCoord G E M U f)
    (s t : R ⟶ X) (hos : IsOpenMap (s.pt : R.ratPt → X.ratPt))
    (hot : IsOpenMap (t.pt : R.ratPt → X.ratPt))
    (ho : ∀ i, IsOpen (U i))
    (hs : ∀ (g : G) (z : D), HolAt (fun d : D => g • d) z)
    [TopologicalSpace (M ≃ₗ[ℝ] M)] [DiscreteTopology (M ≃ₗ[ℝ] M)]
    (hnX : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    (hc : ∀ i, IsConnected (U i)) (hU : ∀ x, ∃ i, x ∈ U i)
    (e : X.ratPt → R.ratPt) (he : Continuous e) (es : ∀ x, s.pt (e x) = x)
    (et : ∀ x, t.pt (e x) = x)
    (hh : ∀ k, ∀ y, HolAt ((U k).domRestrict (f k)) y)
    (orbit : ∀ i j (y : R.ratPt), s.pt y ∈ U i → t.pt y ∈ U j →
      ∃ g : G, g • f i (s.pt y) = f j (t.pt y)) :
    ∃ (tr : I → I → X.ratPt → M ≃ₗ[ℝ] M) (c : I → I → R.ratPt → M ≃ₗ[ℝ] M),
      (∀ i j (r : R.ratPt), s.pt r ∈ U i → t.pt r ∈ U j →
        periodGerm B i j s.pt t.pt r (c i j r)) ∧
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
    fun i => ret_chart_continuation X hnX hz (ho i) (hc i) hs (hh i)
  exact period_models hnX s t B ho hU hos e he es et hf
    (period_orbit hz hn B s t hos hot ho hs hf hh orbit)

#print axioms period_hol_models
end Positive

