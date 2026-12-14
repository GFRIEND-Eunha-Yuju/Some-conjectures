import Mathlib.Topology.KrullDimension

open TopologicalSpace

namespace Q473.CountBridge

variable {X : Type*} [TopologicalSpace X]

theorem dim_le_of_lt_succ {r : ℕ}
    (h : topologicalKrullDim X < ((r + 1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim X ≤ r := by
  unfold topologicalKrullDim Order.krullDim
  apply iSup_le
  intro p
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ ((Order.krullDim_lt_coe_iff.mp h) p))

theorem dim_nonneg_of_point (x : X) : 0 ≤ topologicalKrullDim X := by
  apply Order.krullDim_nonneg_iff.mpr
  exact ⟨⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩⟩

theorem isEmpty_of_dim_lt_zero (h : topologicalKrullDim X < 0) : IsEmpty X :=
  ⟨fun x => (not_le_of_gt h) (dim_nonneg_of_point x)⟩

theorem dim_univ_le (X : Type*) [TopologicalSpace X] :
    topologicalKrullDim {x : X // x ∈ (Set.univ : Set X)} ≤ topologicalKrullDim X :=
  topologicalKrullDim_subspace_le X Set.univ

end Q473.CountBridge
