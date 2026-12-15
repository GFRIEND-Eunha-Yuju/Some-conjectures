import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Set.Finite.Basic

open Set

namespace Q478.Res

/-- A closed resolution with connected fibres over a connected neighbourhood
has connected inverse image. Only surjectivity over the neighbourhood is needed. -/
theorem connected_resolution_preimage {Y X : Type*}
    [TopologicalSpace Y] [TopologicalSpace X] (π : Y → X) (U : Set X)
    (hπ : IsClosedMap π) (hU : IsConnected U)
    (fib : ∀ x ∈ U, IsConnected (π ⁻¹' {x})) :
    IsConnected (π ⁻¹' U) := by
  refine ⟨?_, isPreconnected_closed_iff.mpr ?_⟩
  · obtain ⟨x, hx⟩ := hU.nonempty
    obtain ⟨y, hy⟩ := (fib x hx).nonempty
    change π y = x at hy
    exact ⟨y, show π y ∈ U from hy.symm ▸ hx⟩
  intro A B hA hB cover left right
  have coverImage : U ⊆ π '' A ∪ π '' B := by
    intro x hx
    obtain ⟨y, hy⟩ := (fib x hx).nonempty
    change π y = x at hy
    rcases cover (show y ∈ π ⁻¹' U from show π y ∈ U from hy.symm ▸ hx) with ha | hb
    · exact Or.inl ⟨y, ha, hy⟩
    · exact Or.inr ⟨y, hb, hy⟩
  obtain ⟨a, ha, haA⟩ := left
  obtain ⟨b, hb, hbB⟩ := right
  obtain ⟨x, hx, ⟨y, hyA, hxy⟩, ⟨z, hzB, hxz⟩⟩ :=
    isPreconnected_closed_iff.mp hU.isPreconnected (π '' A) (π '' B)
      (hπ A hA) (hπ B hB) coverImage
      ⟨π a, ha, a, haA, rfl⟩ ⟨π b, hb, b, hbB, rfl⟩
  have coverFibre : π ⁻¹' {x} ⊆ A ∪ B := by
    intro t ht
    change π t = x at ht
    exact cover (show π t ∈ U from ht.symm ▸ hx)
  obtain ⟨w, hw, hwAB⟩ :=
    isPreconnected_closed_iff.mp (fib x hx).isPreconnected A B hA hB coverFibre
      ⟨y, hxy, hyA⟩ ⟨z, hxz, hzB⟩
  change π w = x at hw
  exact ⟨w, show π w ∈ U from hw.symm ▸ hx, hwAB⟩

/-- On the isomorphism locus a lift has finite fibres if its projection
is the original finite-fibre period map. -/
theorem finite_lift_fibres_on {X Y D P : Type*}
    (π : Y → X) (U : Set Y) (period : X → P) (q : D → P) (lift : Y → D)
    (hinj : InjOn π U) (hperiod : ∀ p, (period ⁻¹' {p}).Finite)
    (hlift : ∀ y ∈ U, q (lift y) = period (π y)) (d : D) :
    (U ∩ lift ⁻¹' {d}).Finite := by
  apply Set.Finite.of_injOn (f := π) _ (hinj.mono inter_subset_left) (hperiod (q d))
  rintro y ⟨hy, hd⟩
  change lift y = d at hd
  change period (π y) = q d
  exact (hlift y hy).symm.trans (congrArg q hd)

end Q478.Res
