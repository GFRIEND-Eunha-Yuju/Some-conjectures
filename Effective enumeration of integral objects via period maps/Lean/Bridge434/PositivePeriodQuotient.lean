import PositivePeriodCoarse
import PositivePeriodQuotientLaws

open Q478.Hodge Filter Topology
namespace Positive
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

variable {G D E M X I V R : Type} [Group G] [MulAction G D]
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    [AddCommGroup M] [Module ℝ M] [TopologicalSpace X] [TopologicalSpace R]
    {U : I → Set X} {f : I → X → D} (F : PeriodCoord G E M U f)
    {s t : R → X} {p : X → V}
    (hs : IsOpenMap s) (hs' : Continuous s) (ht : Continuous t)
    (hbase : ∀ y, p (s y) = p (t y)) (hl : ∀ x, ∃ W ∈ 𝓝 x, Set.InjOn p W)
    (hf : ∀ i, chartContinuation G ((U i).domRestrict (f i)))
    (ho : ∀ i, IsOpen (U i))
    {c : I → I → R → M ≃ₗ[ℝ] M}
    (hg : ∀ i j r, s r ∈ U i → t r ∈ U j → periodGerm F i j s t r (c i j r))

include F hs hs' ht hbase hl hf ho hg

theorem period_arrow_laws : PeriodQuotientLaws U s t c := by
  constructor
  · intro i j r r' hi hj es et
    exact period_same_endpoint F hs hs' ht hbase hl (hf i) (ho i) hi es et
      (hg i j r hi hj) (hg i j r' (es ▸ hi) (et ▸ hj))
  · intro i j k r r' r'' hi hj hk em es et
    exact period_endpoint_comp F hs hs' ht hbase hl (hf i) (ho i) hi em es et
      (hg i j r hi hj) (hg j k r' (em ▸ hj) hk) (hg i k r'' (es.symm ▸ hi) (et.symm ▸ hk))

theorem period_quotient_laws [TopologicalSpace (M ≃ₗ[ℝ] M)]
    (B : FiberBundleCore I X (M ≃ₗ[ℝ] M)) (hB : B.baseSet = U)
    {J : Type} {W : J → Set X} {u : ∀ i, W i → B.TotalSpace}
    {H : Subgroup (M ≃ₗ[ℝ] M)}
    (C : RetFrameCoord W u s t (retDeck B) (retBundleArrow B s t c) H)
    (hinj : ∀ x, Function.Injective (fun g => retDeck B g x))
    {Q : Type} [Group Q] (φ : H →* Q) :
    PeriodQuotientLaws W s t (fun i j r => φ (C.ar i j r)) :=
  ((period_arrow_laws F hs hs' ht hbase hl hf ho hg).frame B hB C hinj).map φ

#print axioms period_quotient_laws
end Positive
