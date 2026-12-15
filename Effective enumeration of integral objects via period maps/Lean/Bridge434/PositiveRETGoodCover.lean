import PositiveSAConnected
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import Mathlib.Topology.Connected.LocallyPathConnected

open AlgebraicGeometry Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo

namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

private theorem ret_sa_topology : SATopology := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  exact SATopology.assemblyStep

theorem ret_good_cover (X : SchFT ℂ) :
    ∃ (n : ℕ) (U : Fin n → Set X.ratPt), SA.GoodCover Set.univ U ∧
      (∀ i, (U i).Nonempty → ContractibleSpace (U i)) ∧
      ∀ i j, (U i ∩ U j).Nonempty → ConnectedSpace ↥(U i ∩ U j) := by
  letI : SATopology := ret_sa_topology
  have : SASpace Set.univ X.ratPt :=
    inferInstanceAs (SASpace Set.univ (X.π.An (Sp.pt (RingHom.id ℂ))))
  obtain ⟨n, U, h⟩ := SATopology.exists_good_cover Set.univ X.ratPt
  refine ⟨n, U, h, fun i hi => (h.contractible i hi).space, ?_⟩
  intro i j hij
  have hc := h.good {i, j} (Finset.insert_nonempty _ _)
  rw [show (⋂ a ∈ ({i, j} : Finset (Fin n)), U a) = U i ∩ U j by simp] at hc
  have : ContractibleSpace ↥(U i ∩ U j) := (hc hij).space
  infer_instance

theorem ret_ratPt_locallyPathConnected (X : SchFT ℂ) :
    LocallyPathConnectedSpace X.ratPt := by
  letI : SATopology := ret_sa_topology
  have : SASpace Set.univ X.ratPt :=
    inferInstanceAs (SASpace Set.univ (X.π.An (Sp.pt (RingHom.id ℂ))))
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro V hV
  obtain ⟨W, hx, hw, ho, _, hc⟩ := SA.contractible_basis Set.univ hV
  have : ContractibleSpace W := hc.space
  exact ⟨W, ho.mem_nhds hx, isPathConnected_iff_pathConnectedSpace.mpr inferInstance, hw⟩

theorem ret_open_locallyPathConnected (X : SchFT ℂ) {U : Set X.ratPt} (h : IsOpen U) :
    LocallyPathConnectedSpace U := by
  have := ret_ratPt_locallyPathConnected X
  exact h.locallyPathConnectedSpace

#print axioms ret_good_cover
#print axioms ret_open_locallyPathConnected
end Positive
