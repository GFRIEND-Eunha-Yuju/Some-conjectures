import Q473.Group.Restriction

namespace Q473.GroupTheory

universe u

variable {G : Type u} [Group G] {K V : Type*}

/-- The quotient by the kernel has the same universe as the original group.
A finite-index subgroup preserving a line pulls back to one of equal index. -/
theorem reduce_to_faithful_finiteIndex [Group.IsSolvable G]
    [Field K] [AddCommGroup V] [Module K V] (ρ : G →* Module.End K V)
    (h : ∀ (D : Type u) [Group D] [Group.IsSolvable D]
      (π : D →* Module.End K V), Function.Injective π →
      ∃ H : Subgroup D, H.FiniteIndex ∧
        ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, π g v = a • v) :
    ∃ H : Subgroup G, H.FiniteIndex ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, ρ g v = a • v := by
  obtain ⟨H, hindex, v, hv, hline⟩ :=
    h (G ⧸ ρ.ker) (QuotientGroup.lift ρ.ker ρ le_rfl)
      ((QuotientGroup.injective_lift_iff ρ.ker ρ le_rfl).mpr rfl)
  refine ⟨H.comap (QuotientGroup.mk' ρ.ker), ?_, v, hv, ?_⟩
  · rw [Subgroup.finiteIndex_iff,
      H.index_comap_of_surjective (QuotientGroup.mk'_surjective ρ.ker)]
    exact hindex.index_ne_zero
  · intro g hg
    exact hline (QuotientGroup.mk' ρ.ker g) hg

/-- A common eigenline for a finite-index subgroup of a finite-index subgroup
gives a common eigenline for a finite-index subgroup of the original group. -/
theorem exists_eigenvector_of_restriction_finiteIndex
    [Semiring K] [AddCommMonoid V] [Module K V] (ρ : G →* Module.End K V)
    (H : Subgroup G) (W : Submodule K V)
    (hW : ∀ g ∈ H, ∀ v ∈ W, ρ g v ∈ W) (hH : H.FiniteIndex)
    (h : ∀ π : H →* Module.End K W, ∃ S : Subgroup H, S.FiniteIndex ∧
      ∃ v : W, v ≠ 0 ∧ ∀ g ∈ S, ∃ a : K, π g v = a • v) :
    ∃ S : Subgroup G, S.FiniteIndex ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ S, ∃ a : K, ρ g v = a • v := by
  obtain ⟨S, hS, v, hv, heigen⟩ := h (restrictToInvariantSubmodule ρ H W hW)
  refine ⟨S.map H.subtype, ?_, (v : V), fun hz => hv (Subtype.ext hz), ?_⟩
  · have hrel : (S.map H.subtype).relIndex H = S.index := by
      change ((S.map H.subtype).comap H.subtype).index = S.index
      rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
    rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index (H.map_subtype_le S), hrel]
    exact mul_ne_zero hS.index_ne_zero hH.index_ne_zero
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, ha⟩ := heigen g hg
    exact ⟨a, congrArg (fun x : W => (x : V)) ha⟩

end Q473.GroupTheory
