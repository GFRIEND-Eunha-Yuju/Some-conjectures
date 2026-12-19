import PositiveRETBundleArrowLaw
import PositiveRETBundleChart

namespace Positive
open Topology
set_option maxHeartbeats 1200000

variable {I X R G : Type} [TopologicalSpace X] [TopologicalSpace R] [Group G]
    [TopologicalSpace G] [DiscreteTopology G]
    (Z : FiberBundleCore I X G) (tr : I → I → X → G)
    (htr : ∀ i j x v, Z.coordChange i j x v = tr i j x * v)
    (s t : R → X) (c : I → I → R → G) (hs : Continuous s) (ht : Continuous t)
    (hc : ∀ i j, ContinuousOn (c i j) (s ⁻¹' Z.baseSet i ∩ t ⁻¹' Z.baseSet j))
    (hchange : ∀ i j i' j' r, s r ∈ Z.baseSet i → t r ∈ Z.baseSet j →
      s r ∈ Z.baseSet i' → t r ∈ Z.baseSet j' →
      c i' j' r * tr i i' (s r) = tr j j' (t r) * c i j r)
include htr hs ht hc hchange

theorem ret_bundle_arrow_continuous_map {Y : Type} [TopologicalSpace Y]
    (r : Y → R) (z : Y → Z.TotalSpace) (hr : Continuous r) (hz : Continuous z)
    (he : ∀ y, Z.proj (z y) = s (r y)) :
    Continuous (fun y => retBundleArrow Z s t c (r y) (z y)) := by
  refine ret_bundle_chart_continuous Z
    (fun y : Y => retBundleArrow Z s t c (r y) (z y)) (ht.comp hr) ?_
  intro j y hj
  change t (r y) ∈ Z.baseSet j at hj
  let i := Z.indexAt (s (r y))
  have hi : s (r y) ∈ Z.baseSet i := Z.mem_baseSet_at _
  have ho : IsOpen (s ⁻¹' Z.baseSet i ∩ t ⁻¹' Z.baseSet j) :=
    ((Z.isOpen_baseSet i).preimage hs).inter ((Z.isOpen_baseSet j).preimage ht)
  have hcy : ContinuousAt (fun w => c i j (r w)) y :=
    ((hc i j).continuousAt (ho.mem_nhds (x := r y) ⟨hi,hj⟩)).comp hr.continuousAt
  have hzy : ContinuousAt (fun w => (Z.localTriv i (z w)).2) y := by
    have hz' : z y ∈ (Z.localTriv i).source := by
      change Z.proj (z y) ∈ Z.baseSet i
      rwa [he]
    exact ((ret_bundle_chart_snd Z i).continuousAt
      ((Z.localTriv i).open_source.mem_nhds hz')).comp hz.continuousAt
  have cm : Continuous (fun p : G × G => p.1 * p.2) := continuous_of_discreteTopology
  have hprod : ContinuousAt (fun w => c i j (r w) * (Z.localTriv i (z w)).2) y :=
    cm.continuousAt.comp (hcy.prodMk hzy)
  apply ContinuousAt.continuousWithinAt
  apply hprod.congr_of_eventuallyEq
  filter_upwards [(ho.preimage hr).mem_nhds (x := y) ⟨hi,hj⟩] with w hw
  exact ret_bundle_arrow_chart Z tr htr s t c hchange (r w) (z w)
    (he w).symm i j hw.1 hw.2

theorem ret_bundle_arrow_continuous :
    Continuous (fun p : {p : R × Z.TotalSpace // s p.1 = Z.proj p.2} =>
      retBundleArrow Z s t c p.val.1 p.val.2) :=
  ret_bundle_arrow_continuous_map Z tr htr s t c hs ht hc hchange
    (fun p : {p : R × Z.TotalSpace // s p.1 = Z.proj p.2} => p.val.1)
    (fun p : {p : R × Z.TotalSpace // s p.1 = Z.proj p.2} => p.val.2)
    (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val) (fun p => p.property.symm)

#print axioms ret_bundle_arrow_continuous
end Positive

