import PositiveSAConnected
import PositiveOutsideCode
import PositiveSmoothTest

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.EffectiveVojta
open Q478.External MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def PatchLocus (α : ℂ) (q : EqPatch) : Set (Fin q.1 → ℂ) :=
  {x | q.Holds α (List.ofFn x)}

def PatchTopology (α : ℂ) (q : EqProjective) : Prop :=
  ∀ i : Fin q.1, IsPreconnected (PatchLocus α (q.chart i.val))

theorem patchLocus_eq (α : qbar) (q : EqPatch) :
    PatchLocus (α : ℂ) q =
      {x : Fin q.1 → ℂ | ∀ p ∈ q.2.map (fun p => p.val α q.1), aeval x p = 0} := by
  ext x
  change q.Holds (algebraMap qbar ℂ α) (List.ofFn x) ↔ _
  simp only [EqPatch.Holds, List.length_ofFn, true_and, Set.mem_setOf_eq,
    List.forall_mem_map, Poly.eval_ofFn]

theorem can_patch_preconnected :
    Can (INPUT α : qbar, INPUT q : EqPatch, getE (IsPreconnected (PatchLocus (α : ℂ) q))) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro α q
  rw [patchLocus_eq]
  eff_apply can_sa_preconnected
  all_goals esa_eff

@[effect] theorem can_patch_topology :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT α : M, INPUT q : EqProjective, getE (PatchTopology (α : ℂ) q)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  have hc := eff_iff_computable.mpr
    (EqProjective.primrec_chart.to_comp.comp
      (Computable.fst : Computable (Prod.fst : EqProjective × ℕ → EqProjective)) Computable.snd)
  eff_intro M _ hM α q
  unfold PatchTopology
  eff_apply can_forall_finite
  · eff
  eff_intro i
  eff_apply can_patch_preconnected (inclQbar M α) (q.chart i.val)
  all_goals first | eff | (eff_change getE ((fun t : EqProjective × ℕ => t.1.chart t.2) (q,i.val)); eff)

#print axioms can_patch_topology
end
end Positive
