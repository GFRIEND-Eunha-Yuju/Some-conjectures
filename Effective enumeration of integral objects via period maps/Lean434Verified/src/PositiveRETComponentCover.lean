import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

open OAI.NumberTheory.Transcendence.Curves

namespace Positive

theorem ret_component_cover {E X : Type} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : E → X) (h : FinCovering f) (x : E) :
    IsOpen (connectedComponent x) ∧
      FinCovering (fun z : connectedComponent x => f z.val) ∧
      Function.Surjective (fun z : connectedComponent x => f z.val) := by
  haveI : LocallyPathConnectedSpace E := Covering.locallyPath h.covering
  have ho : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have hc : IsClosed (connectedComponent x) := isClosed_connectedComponent
  have hf : FinCovering (fun z : connectedComponent x => f z.val) :=
    FinCovering.of_proper (h.proper.comp hc.isProperMap_subtypeVal)
      (h.covering.isLocalHomeomorph.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
  refine ⟨ho, hf, Set.range_eq_univ.mp (IsClopen.eq_univ
    ⟨hf.proper.isClosedMap.isClosed_range, hf.covering.isOpenMap.isOpen_range⟩ ?_)⟩
  exact ⟨f x, ⟨x, mem_connectedComponent⟩, rfl⟩

end Positive
