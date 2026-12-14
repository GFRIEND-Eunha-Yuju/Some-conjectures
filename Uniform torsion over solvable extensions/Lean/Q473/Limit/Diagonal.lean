import Mathlib

open Filter Topology

namespace Q473.Limit

/-- One subsequence is eventually constant at each finite level.
The threshold is allowed to depend on the level. -/
theorem exists_stabilizing_subseq {X : ℕ → Type*} [∀ k, Finite (X k)]
    (s : ℕ → ∀ k, X k) :
    ∃ (φ : ℕ → ℕ) (x : ∀ k, X k), StrictMono φ ∧
      ∀ k, ∀ᶠ i in atTop, s (φ i) k = x k := by
  letI : ∀ k, TopologicalSpace (X k) := fun _ => ⊥
  letI : ∀ k, DiscreteTopology (X k) := fun k => discreteTopology_bot (X k)
  obtain ⟨x, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq s
  refine ⟨φ, x, hφ, fun k => ?_⟩
  have hsingle : ∀ᶠ y in 𝓝 (x k), y = x k :=
    (isOpen_discrete {x k}).mem_nhds (Set.mem_singleton _)
  exact (tendsto_pi_nhds.mp hlim k).eventually hsingle

/-- Extract the finite-level group images and the reductions of the vectors
simultaneously, so both limits use the same indices. -/
theorem exists_stabilizing_subgroups_vectors {G : ℕ → Type*} {V : ℕ → Type*}
    [∀ k, Group (G k)] [∀ k, Finite (G k)] [∀ k, Finite (V k)]
    (H : ℕ → ∀ k, Subgroup (G k)) (v : ℕ → ∀ k, V k) :
    ∃ (φ : ℕ → ℕ) (H₀ : ∀ k, Subgroup (G k)) (v₀ : ∀ k, V k), StrictMono φ ∧
      ∀ k, ∀ᶠ i in atTop, H (φ i) k = H₀ k ∧ v (φ i) k = v₀ k := by
  letI : ∀ k, Finite (Subgroup (G k)) := fun k =>
    Finite.of_injective (fun A : Subgroup (G k) => (A : Set (G k))) SetLike.coe_injective
  obtain ⟨φ, x, hφ, hx⟩ := exists_stabilizing_subseq
    (X := fun k => Subgroup (G k) × V k) (fun i k => (H i k, v i k))
  refine ⟨φ, fun k => (x k).1, fun k => (x k).2, hφ, fun k => ?_⟩
  exact (hx k).mono fun _ h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end Q473.Limit
