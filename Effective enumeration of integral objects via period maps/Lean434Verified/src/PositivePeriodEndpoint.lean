import PositivePeriodGerm
open Q478.Hodge Filter Topology
namespace Positive
noncomputable section
set_option maxHeartbeats 4400000
variable {G D E M X I V R : Type} [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace X] [TopologicalSpace R]
  {U : I → Set X} {f : I → X → D} (B : PeriodCoord G E M U f)
  {s t : R → X} {p : X → V}

theorem period_endpoint {i j : I} {r : R} {A : M ≃ₗ[ℝ] M}
    (hs : IsOpenMap s) (ht : Continuous t) (hbase : ∀ y, p (s y) = p (t y))
    (hl : ∀ x, ∃ W ∈ 𝓝 x, Set.InjOn p W)
    (ha : periodGerm B i j s t r A) :
    ∃ g : G, representsChange B i j g A ∧
      ∀ᶠ x in 𝓝 (s r), ∀ᶠ z in 𝓝 (t r), p x = p z → g • f i x = f j z := by
  obtain ⟨g,hg,hA⟩ := ha
  obtain ⟨W,hw,hi⟩ := hl (t r)
  refine ⟨g,hA,?_⟩
  have h := hs.image_mem_nhds (x := r) (hg.and (ht.continuousAt.preimage_mem_nhds hw))
  filter_upwards [h] with x hx
  obtain ⟨y,⟨he,hy⟩,rfl⟩ := hx
  filter_upwards [hw] with z hz
  intro e
  rw [← hi hy hz ((hbase y).symm.trans e)]
  exact he

theorem period_same_endpoint {i j : I} {r r' : R} {A C : M ≃ₗ[ℝ] M}
    (hs : IsOpenMap s) (hs' : Continuous s) (ht : Continuous t)
    (hbase : ∀ y, p (s y) = p (t y)) (hl : ∀ x, ∃ W ∈ 𝓝 x, Set.InjOn p W)
    (hf : chartContinuation G ((U i).domRestrict (f i)))
    (ho : IsOpen (U i)) (hi : s r ∈ U i)
    (es : s r = s r') (et : t r = t r')
    (ha : periodGerm B i j s t r A) (hc : periodGerm B i j s t r' C) :
    A = C := by
  obtain ⟨g,hg,hA⟩ := ha
  obtain ⟨W,hw,inj⟩ := hl (t r)
  have h := hs.image_mem_nhds (x := r) (hg.and (ht.continuousAt.preimage_mem_nhds hw))
  rw [es] at h
  rw [et] at hw
  apply period_germ_unique B hf hs (es ▸ hi) ho _ hc
  refine ⟨g,?_,hA⟩
  filter_upwards [hs'.continuousAt.preimage_mem_nhds h,ht.continuousAt.preimage_mem_nhds hw] with z hz hz'
  obtain ⟨y,⟨he,hy⟩,ey⟩ := hz
  change s y = s z at ey
  have e := inj hy hz' ((hbase y).symm.trans ((congrArg p ey).trans (hbase z)))
  rwa [← ey,← e]

end
end Positive
