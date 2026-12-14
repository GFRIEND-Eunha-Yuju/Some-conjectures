import Q473.Group.WeightSpace
import Q473.Group.WeightStabilizer

/-!
# Finite index of a weight stabilizer for an arbitrary group

For an infinite ambient group the natural cardinality bound alone would
allow an infinite orbit. Linear independence also gives finiteness directly.
-/

namespace Q473.GroupTheory

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : G →* Module.End K V) (A : Subgroup G) [A.Normal]
    (χ : A → K) (v : V) (hv : v ≠ 0) (heig : ∀ a : A, ρ a v = χ a • v)

include hv heig

/-- An occurring weight has a finite conjugacy orbit. -/
theorem conjugateWeight_finite : Finite (Set.range (conjugateWeight A χ)) := by
  classical
  have horbit : ∀ ψ : Set.range (conjugateWeight A χ),
      ∃ g : G, conjugateWeight A χ g = ψ.val := fun ψ => ψ.property
  choose representative hrep using horbit
  apply LinearIndependent.finite (R := K) (f := fun ψ => ρ (representative ψ) v)
  apply linearIndependent_of_joint_eigenvectors (fun a : A => ρ a) Subtype.val _
    Subtype.val_injective
  · intro ψ hz
    apply hv
    have h := congrArg (ρ ((representative ψ)⁻¹)) hz
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, map_zero] at h
  · intro a ψ
    rw [conjugateWeight_eigen ρ A χ v heig, hrep ψ]

/-- A weight stabilizer has finite index without any finiteness condition on the group. -/
theorem weightStabilizer_finiteIndex : (weightStabilizer A χ).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, weightStabilizer_index_eq]
  apply Nat.card_ne_zero.mpr
  exact ⟨⟨⟨_, Set.mem_range_self (1 : G)⟩⟩, conjugateWeight_finite ρ A χ v hv heig⟩

end Q473.GroupTheory
