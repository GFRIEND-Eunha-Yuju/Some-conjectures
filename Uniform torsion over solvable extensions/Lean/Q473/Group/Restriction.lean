import Mathlib

/-!
# Passing a common eigenvector from an invariant submodule to the ambient module
-/

namespace Q473.GroupTheory

variable {G K V : Type*} [Group G] [Semiring K] [AddCommMonoid V] [Module K V]

/-- Restrict the acting group to `H` and the representation space to `W`. -/
def restrictToInvariantSubmodule (ρ : G →* Module.End K V)
    (H : Subgroup G) (W : Submodule K V)
    (hW : ∀ g ∈ H, ∀ v ∈ W, ρ g v ∈ W) : H →* Module.End K W where
  toFun g := (ρ g).restrict (hW g g.property)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ρ (1 : G) (v : V) = (v : V)
    simp only [map_one, Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ρ ((g : G) * (h : G)) (v : V) = ρ g (ρ h (v : V))
    simp only [map_mul, Module.End.mul_apply]

/-- A common eigenvector for the restricted representation is also a common
eigenvector in the original space. Passing from a subgroup of `H` to its image in
`G` multiplies its index by the index of `H`. -/
theorem exists_eigenvector_of_restriction (ρ : G →* Module.End K V)
    (H : Subgroup G) (W : Submodule K V)
    (hW : ∀ g ∈ H, ∀ v ∈ W, ρ g v ∈ W)
    (b : ℕ)
    (h : ∀ π : H →* Module.End K W, ∃ S : Subgroup H, S.index ≤ b ∧
      ∃ v : W, v ≠ 0 ∧ ∀ g ∈ S, ∃ a : K, π g v = a • v) :
    ∃ S : Subgroup G, S.index ≤ H.index * b ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ S, ∃ a : K, ρ g v = a • v := by
  obtain ⟨S, hS, v, hv, heigen⟩ := h (restrictToInvariantSubmodule ρ H W hW)
  refine ⟨S.map H.subtype, ?_, (v : V), fun hz => hv (Subtype.ext hz), ?_⟩
  · have hrel : (S.map H.subtype).relIndex H = S.index := by
      change ((S.map H.subtype).comap H.subtype).index = S.index
      rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
    rw [← Subgroup.relIndex_mul_index (H.map_subtype_le S), hrel, Nat.mul_comm S.index]
    exact Nat.mul_le_mul_left H.index hS
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, ha⟩ := heigen g hg
    exact ⟨a, congrArg (fun x : W => (x : V)) ha⟩

end Q473.GroupTheory
