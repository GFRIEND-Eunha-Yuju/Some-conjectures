import PositivePeriodChange
open Q478.Hodge Filter Topology
namespace Positive
noncomputable section
set_option maxHeartbeats 3500000
variable {G D E M X I : Type} [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace X]
  {U : I → Set X} {f : I → X → D} (B : PeriodCoord G E M U f)
  {i j k : I} {R : Type} [TopologicalSpace R] {s t : R → X}

def periodGerm (i j : I) (s t : R → X) (r : R) (A : M ≃ₗ[ℝ] M) : Prop :=
  ∃ g : G, (∀ᶠ y in 𝓝 r, g • f i (s y) = f j (t y)) ∧ representsChange B i j g A

theorem period_germ_unique (hf : chartContinuation G ((U i).restrict (f i)))
    (hs : IsOpenMap s) {r : R} (hi : s r ∈ U i) (ho : IsOpen (U i))
    {A C : M ≃ₗ[ℝ] M} (ha : periodGerm B i j s t r A)
    (hc : periodGerm B i j s t r C) : A = C := by
  obtain ⟨a,ea,ha⟩ := ha
  obtain ⟨c,ec,hc⟩ := hc
  obtain ⟨V,hV,hopen,hr⟩ := mem_nhds_iff.mp (ea.and ec)
  have hfix : c⁻¹ * a ∈ chartFixers G ((U i).restrict (f i)) := by
    apply hf _ (Subtype.val ⁻¹' (s '' V)) ((hs V hopen).preimage continuous_subtype_val)
      ⟨⟨s r,hi⟩,r,hr,rfl⟩
    rintro ⟨x,hx⟩ ⟨y,hy,eq⟩
    change s y = x at eq
    change (c⁻¹ * a) • f i x = f i x
    rw [← eq,mul_smul,(hV hy).1,← (hV hy).2,inv_smul_smul]
  apply LinearEquiv.ext
  intro v
  apply (B j).injective
  apply Subtype.ext
  rw [ha,hc]
  apply LinearMap.ext
  intro x
  exact congrFun (conjugateMap_eq hfix (show commutesWith (chartFixers G ((U i).restrict (f i)))
    (B i v).val from (B i v).property)) x

theorem period_germ_comp {m : R → X} {r : R} {A C : M ≃ₗ[ℝ] M}
    (ha : periodGerm B i j s m r A) (hc : periodGerm B j k m t r C) :
    periodGerm B i k s t r (C * A) := by
  obtain ⟨a,ea,ha⟩ := ha
  obtain ⟨c,ec,hc⟩ := hc
  refine ⟨c*a,?_,?_⟩
  · filter_upwards [ea,ec] with y hy hz
    rw [mul_smul,hy,hz]
  · intro v
    change (B k (C (A v))).val = _
    rw [hc,ha]
    apply LinearMap.ext
    intro x
    change conjugateMap c (conjugateMap a (B i v).val) x = conjugateMap (c*a) (B i v).val x
    simp only [conjugateMap,mul_inv_rev,mul_smul]

theorem period_germ_pull {Y : Type} [TopologicalSpace Y] {p : Y → R} {y : Y}
    (hp : ContinuousAt p y) {A : M ≃ₗ[ℝ] M} (ha : periodGerm B i j s t (p y) A) :
    periodGerm B i j (s ∘ p) (t ∘ p) y A := by
  obtain ⟨a,ea,h⟩ := ha
  exact ⟨a,hp.eventually ea,h⟩

end
end Positive
