import Mathlib

/-!
# Passing from a finite-index line stabilizer to a closed one

Only the orbit map at the chosen vector needs to be continuous. For a
coordinate space, projection along a nonzero coordinate gives a continuous
retraction onto the line even when the field is incomplete.
-/

namespace Q473.Limit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Type*} [Field K]

/-- Taking the topological closure preserves a closed invariant line
and can only decrease the finite index. -/
theorem topologicalClosure_preserves_line
    {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (H : Subgroup G) [H.FiniteIndex] (ρ : G →* Module.End K V) (v : V)
    (hcont : Continuous fun g => ρ g v)
    (hclosed : IsClosed {x : V | ∃ a : K, x = a • v})
    (hline : ∀ g ∈ H, ∃ a : K, ρ g v = a • v) :
    H.topologicalClosure.FiniteIndex ∧ IsClosed (H.topologicalClosure : Set G) ∧
      ∀ g ∈ H.topologicalClosure, ∃ a : K, ρ g v = a • v := by
  refine ⟨Subgroup.finiteIndex_of_le H.le_topologicalClosure,
    H.isClosed_topologicalClosure, ?_⟩
  have hc : IsClosed {g : G | ∃ a : K, ρ g v = a • v} := hclosed.preimage hcont
  exact fun _ hg => closure_minimal (s := (H : Set G)) (fun g h => hline g h) hc hg

variable {N : Type*} [TopologicalSpace K] [T2Space K] [ContinuousMul K]

/-- A line in an arbitrary product of copies of a Hausdorff field is closed.
Multiplication is the only field operation whose continuity is used. -/
theorem isClosed_coord_line (v : N → K) :
    IsClosed {x : N → K | ∃ a : K, x = a • v} := by
  by_cases hv : v = 0
  · subst v
    simpa using (isClosed_singleton : IsClosed ({0} : Set (N → K)))
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have heq : {x : N → K | ∃ a : K, x = a • v} =
      {x : N → K | x = (x i * (v i)⁻¹) • v} := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      change a • v = (a * v i * (v i)⁻¹) • v
      rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]
    · intro hx
      exact ⟨_, hx⟩
  rw [heq]
  apply isClosed_eq continuous_id
  apply continuous_pi
  intro j
  exact ((continuous_apply i).mul continuous_const).mul continuous_const

/-- Coordinate representations require no separate closedness hypothesis. -/
theorem topologicalClosure_preserves_coord_line
    (H : Subgroup G) [H.FiniteIndex] (ρ : G →* Module.End K (N → K)) (v : N → K)
    (hcont : Continuous fun g => ρ g v)
    (hline : ∀ g ∈ H, ∃ a : K, ρ g v = a • v) :
    H.topologicalClosure.FiniteIndex ∧ IsClosed (H.topologicalClosure : Set G) ∧
      ∀ g ∈ H.topologicalClosure, ∃ a : K, ρ g v = a • v :=
  topologicalClosure_preserves_line H ρ v hcont (isClosed_coord_line v) hline

end Q473.Limit
