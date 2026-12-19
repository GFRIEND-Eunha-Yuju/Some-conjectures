import PositivePeriodEndpointComp
import PositiveRETCoarseData
open Q478.Hodge Filter Topology
namespace Positive
set_option maxHeartbeats 5500000

theorem period_coarse {G D E M X I J V R : Type} [Group G] [MulAction G D]
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    [AddCommGroup M] [Module ℝ M] [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace V] [TopologicalSpace (M ≃ₗ[ℝ] M)]
    {U : I → Set X} {f : I → X → D} (B : PeriodCoord G E M U f)
    (s t : R → X) (p : X → V)
    (hs : IsOpenMap s) (hs' : Continuous s) (ht : Continuous t)
    (hbase : ∀ y, p (s y) = p (t y)) (hl : ∀ x, ∃ W ∈ 𝓝 x, Set.InjOn p W)
    (hf : ∀ i, chartContinuation G ((U i).domRestrict (f i)))
    (ho : ∀ i, IsOpen (U i)) (hp : Continuous p)
    (hop : IsOpenMap (fun r => (⟨(s r,t r),hbase r⟩ : retPair p)))
    (hsur : Function.Surjective (fun r => (⟨(s r,t r),hbase r⟩ : retPair p)))
    (W : J → Set V) (a : J → I) (u : ∀ j, W j → X)
    (hu : ∀ j, Continuous (u j)) (hpu : ∀ j x, p (u j x) = x.val)
    (ha : ∀ j x, u j x ∈ U (a j))
    (c : I → I → R → M ≃ₗ[ℝ] M)
    (hc : ∀ i j, ContinuousOn (c i j) (s ⁻¹' U i ∩ t ⁻¹' U j))
    (hg : ∀ i j r, s r ∈ U i → t r ∈ U j → periodGerm B i j s t r (c i j r)) :
    ∃ (tr : J → J → V → M ≃ₗ[ℝ] M) (d : I → J → X → M ≃ₗ[ℝ] M),
      (∀ j l, ContinuousOn (tr j l) (W j ∩ W l)) ∧
      (∀ j x, x ∈ W j → tr j j x = 1) ∧
      (∀ j l m x, x ∈ W j → x ∈ W l → x ∈ W m → tr l m x * tr j l x = tr j m x) ∧
      (∀ i j, ContinuousOn (d i j) (U i ∩ p ⁻¹' W j)) ∧
      (∀ i k j l r, s r ∈ U i → t r ∈ U k → p (s r) ∈ W j → p (t r) ∈ W l →
        d k l (t r) * c i k r = tr j l (p (s r)) * d i j (s r)) := by
  have mul (i j k : I) (r u v : R) (hi : s r ∈ U i) (hj : t r ∈ U j)
      (hk : t u ∈ U k) (em : t r = s u) (es : s v = s r) (et : t v = t u) :
      c j k u * c i j r = c i k v :=
    period_endpoint_comp B hs hs' ht hbase hl (hf i) (ho i) hi em es et
      (hg i j r hi hj) (hg j k u (em ▸ hj) hk) (hg i k v (es.symm ▸ hi) (et.symm ▸ hk))
  refine ret_coarse_data p hp s t hbase hop hsur U W a u hu hpu ha c hc ?_ mul ?_
  · intro i j r r' hi hj es et
    exact period_same_endpoint B hs hs' ht hbase hl (hf i) (ho i) hi es et
      (hg i j r hi hj) (hg i j r' (es ▸ hi) (et ▸ hj))
  · intro i r hi e
    exact mul_right_cancel ((mul i i i r r r hi (e ▸ hi) (e ▸ hi) e.symm rfl rfl).trans
      (one_mul (c i i r)).symm)

#print axioms period_coarse
end Positive
