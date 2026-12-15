import PositiveRETBundleAction

namespace Positive

theorem ret_deck_continuous {I X G : Type} [TopologicalSpace X] [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (Z : FiberBundleCore I X G)
    (h : ∀ i j x (v g : G), Z.coordChange i j x (v * g) = Z.coordChange i j x v * g)
    (g : G) : Continuous (retDeck Z g) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let e := (Z.localTrivAt z.1).toOpenPartialHomeomorph
  have hz : z ∈ e.source := Z.mem_baseSet_at z.1
  refine (e.continuousAt_iff_continuousAt_comp_left ?_).mpr ?_
  · exact e.open_source.mem_nhds hz
  have he : e ∘ retDeck Z g = fun w => ((e w).1, (e w).2 * g⁻¹) := by
    funext w
    exact Prod.ext rfl (h (Z.indexAt w.1) (Z.indexAt z.1) w.1 w.2 g⁻¹)
  rw [he]
  have hm : Continuous (fun v : G => v * g⁻¹) := continuous_of_discreteTopology
  exact (e.continuousAt hz).fst.prodMk (hm.continuousAt.comp (e.continuousAt hz).snd)

end Positive
