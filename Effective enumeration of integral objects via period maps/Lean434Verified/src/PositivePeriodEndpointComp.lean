import PositivePeriodEndpoint
open Q478.Hodge Filter Topology
namespace Positive
noncomputable section
set_option maxHeartbeats 4400000
variable {G D E M X I V R : Type} [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace X] [TopologicalSpace R]
  {U : I → Set X} {f : I → X → D} (B : PeriodCoord G E M U f)
  {s t : R → X} {p : X → V}

theorem period_endpoint_comp {i j k : I} {r u v : R} {A C F : M ≃ₗ[ℝ] M}
    (hs : IsOpenMap s) (hs' : Continuous s) (ht : Continuous t)
    (hbase : ∀ y, p (s y) = p (t y)) (hl : ∀ x, ∃ W ∈ 𝓝 x, Set.InjOn p W)
    (hf : chartContinuation G ((U i).domRestrict (f i)))
    (ho : IsOpen (U i)) (hi : s r ∈ U i)
    (em : t r = s u) (es : s v = s r) (et : t v = t u)
    (ha : periodGerm B i j s t r A) (hc : periodGerm B j k s t u C)
    (hd : periodGerm B i k s t v F) : C * A = F := by
  obtain ⟨a,ea,ha⟩ := ha
  obtain ⟨c,ec,hc⟩ := hc
  obtain ⟨W,hw,inj⟩ := hl (t u)
  have h₂ := hs.image_mem_nhds (x := u) (ec.and (ht.continuousAt.preimage_mem_nhds hw))
  rw [← em] at h₂
  have h₁ := hs.image_mem_nhds (x := r) (ea.and (ht.continuousAt.preimage_mem_nhds h₂))
  rw [← es] at h₁
  rw [← et] at hw
  apply period_germ_unique B hf hs (es.symm ▸ hi) ho _ hd
  refine ⟨c*a,?_,?_⟩
  · filter_upwards [hs'.continuousAt.preimage_mem_nhds h₁,ht.continuousAt.preimage_mem_nhds hw] with z hz hz'
    obtain ⟨y,⟨ey,hy⟩,eyz⟩ := hz
    obtain ⟨w,⟨ew,hw'⟩,ewy⟩ := hy
    change s y = s z at eyz
    change s w = t y at ewy
    have eq : t w = t z := inj hw' hz' (by rw [← hbase,← hbase,ewy,← hbase,eyz])
    rw [mul_smul,← eyz,ey,← ewy,ew,eq]
  · intro x
    change (B k (C (A x))).val = _
    rw [hc,ha]
    apply LinearMap.ext
    intro y
    change conjugateMap c (conjugateMap a (B i x).val) y = conjugateMap (c*a) (B i x).val y
    simp only [conjugateMap,mul_inv_rev,mul_smul]

#print axioms period_endpoint_comp
end
end Positive
