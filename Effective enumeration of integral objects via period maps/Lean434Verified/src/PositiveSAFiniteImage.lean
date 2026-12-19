import PositivePatchTopology
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
namespace Positive

theorem sa_finite_image {X D : Type} [SACoord X] [TopologicalSpace X]
    [SASpace Set.univ X] [TopologicalSpace D] [DiscreteTopology D]
    [SATopology] (f : X → D) (hf : Continuous f) : (Set.range f).Finite := by
  classical
  obtain ⟨n,U,h⟩ := SATopology.exists_good_cover Set.univ X
  have hfin (i : Fin n) : (f '' U i).Finite := by
    by_cases hi : (U i).Nonempty
    · have hc := (h.contractible i hi).space
      have hcon : IsConnected (U i) := isConnected_iff_connectedSpace.mpr inferInstance
      exact (hcon.isPreconnected.image f hf.continuousOn).subsingleton.finite
    · rw [Set.not_nonempty_iff_eq_empty.mp hi, Set.image_empty]
      exact Set.finite_empty
  apply (Set.finite_iUnion hfin).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := h.cover x
  exact Set.mem_iUnion.mpr ⟨i,x,hi,rfl⟩

#print axioms sa_finite_image
end Positive
