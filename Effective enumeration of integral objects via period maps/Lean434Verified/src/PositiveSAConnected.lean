import PositiveConnectedCover
import AlgebraicOracle
import OAI.NumberTheory.Transcendence.Geo.SA.EffTopology
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem goodCover_preconnected_iff {X : Type} [SACoord X] [TopologicalSpace X]
    {m : ℕ} {U : Fin m → Set X} (h : SA.GoodCover ∅ U) :
    PreconnectedSpace X ↔ coverCrosses U := by
  apply preconnectedSpace_cover_iff U h.isOpen h.cover
  intro i
  by_cases hi : (U i).Nonempty
  · letI : ContractibleSpace (U i) := (h.contractible i hi).space
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  · rw [Set.not_nonempty_iff_eq_empty.mp hi]
    exact isPreconnected_empty

section
variable [ESATheory]

@[effect] theorem can_sa_has_point :
    Can (ESPACE X, SAINPUT p : X → Prop, getE (∃ x, p x)) := by
  eff_intro' X p
  eff_apply esa.decide
  esa_eff

@[effect] theorem can_sa_patch_point :
    Can (ESPACE X, INPUT p : SAMap X Prop, getE (∃ x, x ∈ p.asSet)) := by
  eff_intro' X p
  eff_apply esa.decide
  esa_eff

@[effect] theorem can_sa_patch_pair :
    Can (ESPACE X, INPUT p q : SAMap X Prop, getE (∃ x, x ∈ p.asSet ∧ x ∈ q.asSet)) := by
  eff_intro' X p q
  eff_apply esa.decide
  esa_eff

theorem can_sa_coverCrosses :
    Can (ESPACE X, INPUT m : ℕ, INPUT U : Fin m → SAMap X Prop,
      getE (coverCrosses (fun i => (U i).asSet))) := by
  eff_intro' X m U
  unfold coverCrosses
  simp only [exists_and_left]
  eff

theorem can_sa_space_preconnected_aux [SATopology] :
    Can (ESPACE X, getE (PreconnectedSpace X)) := by
  eff_intro' X
  eff_obtain U hU := esa.good_cover X
  · eff
  rw [goodCover_preconnected_iff hU]
  eff_apply can_sa_coverCrosses X U.1 U.2
  all_goals eff

end

@[effect] theorem can_sa_space_preconnected :
    Can (ESPACE X, getE (PreconnectedSpace X)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  letI : SATopology := SATopology.assemblyStep
  exact can_sa_space_preconnected_aux

@[effect] theorem can_sa_preconnected :
    Can (ESPACE X, SAINPUT p : X → Prop, getE (IsPreconnected {x | p x})) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro' X p
  rw [isPreconnected_iff_preconnectedSpace]
  eff_apply can_sa_space_preconnected (Subtype p)
  esa_eff

@[effect] theorem can_sa_connected :
    Can (ESPACE X, SAINPUT p : X → Prop, getE (IsConnected {x | p x})) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro' X p
  simp only [IsConnected, Set.Nonempty, Set.mem_setOf_eq]
  esa_eff

#print axioms can_sa_space_preconnected
#print axioms can_sa_preconnected
#print axioms can_sa_connected
end
end Positive

