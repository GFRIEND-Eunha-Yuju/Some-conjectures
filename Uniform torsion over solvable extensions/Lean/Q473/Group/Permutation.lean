import Mathlib

/-! The permutation bound for the conjugation action on a normal subgroup modulo the center. -/

namespace Q473.GroupTheory

variable {G : Type*} [Group G]

/-- The kernel of conjugation on a normal subgroup is its centralizer. -/
theorem centralizer_eq_conjNormal_ker (N : Subgroup G) [N.Normal] :
    Subgroup.centralizer (N : Set G) = (MulAut.conjNormal (H := N)).ker := by
  ext g
  rw [Subgroup.mem_centralizer_iff, MonoidHom.mem_ker]
  constructor
  · intro h
    refine MulEquiv.ext fun n => Subtype.ext ?_
    change g * (n : G) * g⁻¹ = (n : G)
    exact mul_inv_eq_iff_eq_mul.mpr (h n n.property).symm
  · intro h n hn
    have he : g * n * g⁻¹ = n :=
      congrArg (fun f : MulAut N => (f ⟨n, hn⟩ : G)) h
    exact (mul_inv_eq_iff_eq_mul.mp he).symm

/-- Forgetting the group structure embeds the conjugation image in the permutation group. -/
theorem index_centralizer_le_factorial [Finite G] (N : Subgroup G) [N.Normal] :
    (Subgroup.centralizer (N : Set G)).index ≤ (Nat.card N).factorial := by
  classical
  letI := Fintype.ofFinite N
  rw [centralizer_eq_conjNormal_ker, Subgroup.index_ker]
  calc
    _ ≤ Nat.card (Equiv.Perm N) := by
      apply Nat.card_le_card_of_injective
        (fun f : (MulAut.conjNormal (H := N)).range => f.val.toEquiv)
      intro f g h
      exact Subtype.ext (MulEquiv.ext fun x => congrArg (fun e : Equiv.Perm N => e x) h)
    _ = (Nat.card N).factorial := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm]

/-- Pull the kernel of conjugation on the image of a normal subgroup in the central
quotient back to the original group. The relative index also covers the case in which
the normal subgroup does not contain the center. -/
theorem centralActionKernel_index_le_factorial [Finite G] (N : Subgroup G) [N.Normal] :
    ((Subgroup.centralizer
      (N.map (QuotientGroup.mk' (Subgroup.center G)) : Set (G ⧸ Subgroup.center G))).comap
        (QuotientGroup.mk' (Subgroup.center G))).index ≤
      ((Subgroup.center G).relIndex N).factorial := by
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have h := index_centralizer_le_factorial (N.map (QuotientGroup.mk' (Subgroup.center G)))
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk'] at h
  exact h

end Q473.GroupTheory
