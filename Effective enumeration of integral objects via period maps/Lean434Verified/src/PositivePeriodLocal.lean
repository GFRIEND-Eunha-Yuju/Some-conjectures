import PositivePeriodChange

open Q478.Hodge Filter Topology
namespace Positive
noncomputable section

set_option maxHeartbeats 3200000

variable {G D E M X I : Type} [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace X]
  {U : I → Set X} {f : I → X → D} (B : PeriodCoord G E M U f)
  {i j : I} {R : Type} [TopologicalSpace R] {s t : R → X} {W : Set R}

theorem period_change_local [TopologicalSpace (M ≃ₗ[ℝ] M)]
    (hf : chartContinuation G ((U i).restrict (f i)))
    (hs : IsOpenMap s) (hW : IsOpen W) (hsi : ∀ r ∈ W, s r ∈ U i)
    (h : ∀ r ∈ W, ∃ (g : G) (A : M ≃ₗ[ℝ] M),
      (∀ᶠ y in 𝓝 r, g • f i (s y) = f j (t y)) ∧ representsChange B i j g A) :
    ∃ c : R → M ≃ₗ[ℝ] M, ContinuousOn c W ∧
      ∀ r ∈ W, ∃ g : G, (∀ᶠ y in 𝓝 r, g • f i (s y) = f j (t y)) ∧
        representsChange B i j g (c r) := by
  classical
  let p : W → U i := fun y => ⟨s y.val, hsi y.val y.property⟩
  have hp : IsOpenMap p := by
    intro V hV
    have he : p '' V = Subtype.val ⁻¹' (s '' (Subtype.val '' V)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.val, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
        exact ⟨y, hy, Subtype.ext hyx⟩
    rw [he]
    exact (hs _ (hW.isOpenMap_subtype_val _ hV)).preimage continuous_subtype_val
  have hex : ∀ r : R, ∃ A : M ≃ₗ[ℝ] M, r ∈ W → ∃ g : G,
      (∀ᶠ y in 𝓝 r, g • f i (s y) = f j (t y)) ∧ representsChange B i j g A := by
    intro r
    by_cases hr : r ∈ W
    · obtain ⟨g, A, hg⟩ := h r hr
      exact ⟨A, fun _ => ⟨g, hg⟩⟩
    · exact ⟨1, fun hr' => (hr hr').elim⟩
  choose c hc using hex
  refine ⟨c, ?_, hc⟩
  intro r hr
  obtain ⟨g, hg, ha⟩ := hc r hr
  obtain ⟨V, hV, ho, hv⟩ := mem_nhds_iff.mp hg
  have he : (fun _ : R => c r) =ᶠ[𝓝 r] c := by
    filter_upwards [ho.mem_nhds hv, hW.mem_nhds hr] with y hy hyW
    obtain ⟨b, hb, hc'⟩ := hc y hyW
    apply period_change_germ_unique B ha hc' hf hp (r := ⟨y, hyW⟩)
    have hy' : ∀ᶠ z in 𝓝 y, g • f i (s z) = b • f i (s z) := by
      filter_upwards [ho.mem_nhds hy, hb] with z hz hzb
      exact Eq.trans (hV hz) hzb.symm
    have hval : Tendsto (Subtype.val : W → R) (𝓝 (⟨y, hyW⟩ : W)) (𝓝 y) :=
      continuous_subtype_val.continuousAt
    exact hval.eventually hy'
  have hat : ContinuousAt c r := tendsto_const_nhds.congr' he
  exact hat.continuousWithinAt

end
end Positive

#print axioms Positive.period_change_local
