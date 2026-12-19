import Mathlib

namespace Positive

theorem ret_bundle_chart_continuous {I X G Y : Type} [TopologicalSpace X]
    [TopologicalSpace G] [TopologicalSpace Y] (Z : FiberBundleCore I X G)
    (F : Y → Z.TotalSpace) (hb : Continuous (Z.proj ∘ F))
    (hc : ∀ i, ContinuousOn (fun y => (Z.localTriv i (F y)).2)
      ((Z.proj ∘ F) ⁻¹' Z.baseSet i)) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let i := Z.indexAt (Z.proj (F y))
  have hy := ((Z.isOpen_baseSet i).preimage hb).mem_nhds
    (x := y) (Z.mem_baseSet_at (Z.proj (F y)))
  refine ((Z.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
    ?_).mpr ?_
  · exact hy
  · exact hb.continuousAt.prodMk ((hc i).continuousAt hy)

theorem ret_bundle_chart_snd {I X G : Type} [TopologicalSpace X] [TopologicalSpace G]
    (Z : FiberBundleCore I X G) (i : I) :
    ContinuousOn (fun z : Z.TotalSpace => (Z.localTriv i z).2) (Z.proj ⁻¹' Z.baseSet i) :=
  (Z.localTriv i).toOpenPartialHomeomorph.continuousOn.snd

end Positive
