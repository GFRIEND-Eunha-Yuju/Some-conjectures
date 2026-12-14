import Q473.Group.Characters
import Q473.Group.Permutation

namespace Q473.GroupTheory

variable {G : Type*} [Group G]

/-- Conjugation on a finite normal subgroup has finite image, even in an infinite group. -/
theorem centralizer_finiteIndex_of_finite_normal (N : Subgroup G) [N.Normal] [Finite N] :
    (Subgroup.centralizer (N : Set G)).FiniteIndex := by
  haveI : Finite (MulAut N) := by
    apply Finite.of_injective (fun f : MulAut N => (f : N → N))
    intro f g h
    exact MulEquiv.ext (fun x => congrFun h x)
  rw [centralizer_eq_conjNormal_ker]
  infer_instance

/-- Only the image of the normal subgroup in the central quotient needs to be finite. -/
theorem centralActionKernel_finiteIndex (N : Subgroup G) [N.Normal]
    [Finite (N ⧸ (Subgroup.center G).subgroupOf N)] :
    (centralActionKernel N).FiniteIndex := by
  haveI : Finite (N.map (QuotientGroup.mk' (Subgroup.center G))) := by
    apply Nat.finite_of_card_ne_zero
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
    change Nat.card (N ⧸ (Subgroup.center G).subgroupOf N) ≠ 0
    exact Nat.card_pos.ne'
  refine ⟨?_⟩
  rw [centralActionKernel, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
  exact (centralizer_finiteIndex_of_finite_normal
    (N.map (QuotientGroup.mk' (Subgroup.center G)))).index_ne_zero

/-- If both the conjugated subgroup and the kernel are finite modulo the center,
then the whole group is finite modulo its center. -/
theorem center_finiteIndex_of_centralActionKernel (N : Subgroup G) [N.Normal]
    [Finite (N ⧸ (Subgroup.center G).subgroupOf N)]
    [Finite (centralActionKernel N ⧸ (Subgroup.center G).subgroupOf (centralActionKernel N))] :
    (Subgroup.center G).FiniteIndex := by
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index (center_le_centralActionKernel N)]
  refine mul_ne_zero ?_ (centralActionKernel_finiteIndex N).index_ne_zero
  change Nat.card
    (centralActionKernel N ⧸ (Subgroup.center G).subgroupOf (centralActionKernel N)) ≠ 0
  exact Nat.card_pos.ne'

end Q473.GroupTheory
