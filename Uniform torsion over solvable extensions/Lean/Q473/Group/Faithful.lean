import Mathlib

namespace Q473.GroupTheory

universe u

variable {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]
  {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A bound for faithful actions suffices for all finite solvable actions.
The quotient stays in the universe of the original group, and the inverse
image of a subgroup under the quotient map has exactly the same index. -/
theorem reduce_to_faithful (ρ : G →* Module.End K V) (b : ℕ)
    (h : ∀ (D : Type u) [Group D] [Finite D] [Group.IsSolvable D]
      (π : D →* Module.End K V), Function.Injective π →
      ∃ H : Subgroup D, H.index ≤ b ∧
        ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, π g v = a • v) :
    ∃ H : Subgroup G, H.index ≤ b ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, ρ g v = a • v := by
  obtain ⟨H, hindex, v, hv, hline⟩ :=
    h (G ⧸ ρ.ker) (QuotientGroup.lift ρ.ker ρ le_rfl)
      ((QuotientGroup.injective_lift_iff ρ.ker ρ le_rfl).mpr rfl)
  refine ⟨H.comap (QuotientGroup.mk' ρ.ker), ?_, v, hv, ?_⟩
  · rw [H.index_comap_of_surjective (QuotientGroup.mk'_surjective ρ.ker)]
    exact hindex
  · intro g hg
    exact hline (QuotientGroup.mk' ρ.ker g) hg

end Q473.GroupTheory
