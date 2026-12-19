import PositivePatchTopology

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.EffectiveVojta
open Q478.External MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def PatchOverlap (α : ℂ) (q : EqProjective) : Prop :=
  (∃ i : Fin q.1, (PatchLocus α (q.chart i.val)).Nonempty) ∧
  ∀ i j : Fin q.1, (PatchLocus α (q.chart i.val)).Nonempty →
    (PatchLocus α (q.chart j.val)).Nonempty →
    ∃ x ∈ PatchLocus α (q.chart i.val), x j ≠ 0

@[effect] theorem can_patch_chart :
    Can (INPUT q : EqProjective, INPUT i : ℕ, getE (q.chart i)) := by
  have hc := eff_iff_computable.mpr
    (EqProjective.primrec_chart.to_comp.comp
      (Computable.fst : Computable (Prod.fst : EqProjective × ℕ → EqProjective)) Computable.snd)
  eff_intro q i
  eff_change getE ((fun t : EqProjective × ℕ => t.1.chart t.2) (q,i))
  eff

@[effect] theorem can_patch_nonempty :
    Can (INPUT α : qbar, INPUT q : EqPatch, getE (PatchLocus (α : ℂ) q).Nonempty) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro α q
  rw [patchLocus_eq]
  simp only [Set.Nonempty, Set.mem_setOf_eq]
  eff_apply esa.decide
  esa_eff

@[effect] theorem can_patch_coordinate :
    Can (INPUT α : qbar, INPUT q : EqPatch, INPUT j : Fin q.1,
      getE (∃ x ∈ PatchLocus (α : ℂ) q, x j ≠ 0)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro α q j
  rw [patchLocus_eq]
  simp only [Set.mem_setOf_eq]
  eff_apply esa.decide
  esa_eff

theorem can_patch_overlap_qbar :
    Can (INPUT α : qbar, INPUT q : EqProjective, getE (PatchOverlap (α : ℂ) q)) := by
  unfold PatchOverlap
  eff

@[effect] theorem can_patch_overlap :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT α : M, INPUT q : EqProjective, getE (PatchOverlap (α : ℂ) q)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro M _ hM α q
  eff_apply can_patch_overlap_qbar (inclQbar M α) q
  all_goals eff

#print axioms can_patch_overlap
end
end Positive
