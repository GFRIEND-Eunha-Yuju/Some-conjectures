import PositivePeriodCoord

open Q478.Hodge Filter Topology
namespace Positive
noncomputable section

set_option maxHeartbeats 3200000

variable {G D E M X I : Type} [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace X]
  {U : I → Set X} {f : I → X → D} (B : PeriodCoord G E M U f)
  {i j : I} {R : Type} [TopologicalSpace R] {p : R → U i} {q : R → U j}

theorem period_change_exists [Nonempty R] [BaireSpace R] [Countable G]
    [TopologicalSpace D] [T2Space D]
    (hf : chartContinuation G ((U i).restrict (f i)))
    (ht : chartContinuation G ((U j).restrict (f j)))
    (hp : IsOpenMap p) (hq : IsOpenMap q)
    (hs : ∀ g : G, Continuous (fun r => g • f i (p r).val))
    (he : Continuous (fun r => f j (q r).val))
    (orbit : ∀ r, ∃ g : G, g • f i (p r).val = f j (q r).val)
    (extend : ∀ (g : G) (V : Set R), IsOpen V → V.Nonempty →
      Set.EqOn (fun r => g • f i (p r).val) (fun r => f j (q r).val) V →
      (fun r => g • f i (p r).val) = (fun r => f j (q r).val)) :
    ∃ (g : G) (A : M ≃ₗ[ℝ] M),
      (∀ r, g • f i (p r).val = f j (q r).val) ∧ representsChange B i j g A := by
  obtain ⟨g, e, hg, heq⟩ := linear_chart_change (K := ℝ) (E := E)
    hf ht hp hq hs he orbit extend
  refine ⟨g, ((B i).trans e).trans (B j).symm, hg, ?_⟩
  intro v
  change (B j ((B j).symm (e (B i v)))).val = _
  rw [LinearEquiv.apply_symm_apply]
  exact heq g hg (B i v)

theorem period_change_unique [Nonempty R] {g b : G} {A C : M ≃ₗ[ℝ] M}
    (ha : representsChange B i j g A) (hc : representsChange B i j b C)
    (hf : chartContinuation G ((U i).restrict (f i))) (hp : IsOpenMap p)
    (h : ∀ r, g • f i (p r).val = b • f i (p r).val) : A = C := by
  have he := change_comp B ha (change_one B (i := j)) hc hf hp
    (fun r => by rw [one_smul]; exact h r)
  simpa using he

theorem period_change_germ_unique {g b : G} {A C : M ≃ₗ[ℝ] M}
    (ha : representsChange B i j g A) (hc : representsChange B i j b C)
    (hf : chartContinuation G ((U i).restrict (f i))) (hp : IsOpenMap p)
    {r : R} (h : ∀ᶠ y in 𝓝 r, g • f i (p y).val = b • f i (p y).val) : A = C := by
  obtain ⟨V, hV, ho, hr⟩ := mem_nhds_iff.mp h
  letI : Nonempty V := ⟨⟨r, hr⟩⟩
  exact period_change_unique B ha hc hf (hp.comp ho.isOpenMap_subtype_val)
    (fun y => hV y.property)

end
end Positive

#print axioms Positive.period_change_exists
#print axioms Positive.period_change_germ_unique
