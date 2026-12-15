import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

namespace Positive

theorem connected_pullback {A B E : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E] [ConnectedSpace E] [T2Space B] (r : A → B) (hr : IsProperMap r)
    (hc : ∀ b, ConnectedSpace ↥(r ⁻¹' {b})) (f : E → B) (hf : Continuous f) :
    ConnectedSpace {z : A × E // r z.1 = f z.2} := by
  have fibers : ∀ y : B × E, IsConnected (Prod.map r (@id E) ⁻¹' {y}) := by
    rintro ⟨b, e⟩
    have eq : Prod.map r (@id E) ⁻¹' {(b, e)} =
        (fun a : A => (a, e)) '' (r ⁻¹' {b}) := by
      ext ⟨a, x⟩
      simp [Prod.map, and_assoc, eq_comm]
    rw [eq]
    exact (isConnected_iff_connectedSpace.mpr (hc b)).image _
      (continuous_id.prodMk continuous_const).continuousOn
  have proper := hr.prodMap (isProperMap_id (X := E))
  have quot := proper.isClosedMap.isQuotientMap proper.continuous
    (show Function.Surjective (Prod.map r (@id E)) from fun y => (fibers y).1)
  have graph : IsConnected {y : B × E | y.1 = f y.2} := by
    have eq : {y : B × E | y.1 = f y.2} = Set.range (fun e => (f e, e)) := by
      ext ⟨b, e⟩
      simp [eq_comm]
    rw [eq]
    exact isConnected_range (hf.prodMk continuous_id)
  exact isConnected_iff_connectedSpace.mp
    (quot.isCoinducing.isConnected_preimage_of_isClosed fibers
      (isClosed_eq continuous_fst (hf.comp continuous_snd)) graph)

end Positive
