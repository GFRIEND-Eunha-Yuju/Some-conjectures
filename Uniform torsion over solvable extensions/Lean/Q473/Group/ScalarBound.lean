import Mathlib
import Q473.Group.Centralizer
import Q473.Group.Characters
import Q473.Group.Conjugation
import Q473.Group.Permutation
import Q473.Group.ScalarCenter

/-! # The scalar branch of the solvable linear group bound -/

namespace Q473.GroupTheory

open Subgroup

variable {G K V : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

/-- When every abelian normal subgroup acts by scalars, the center of a
faithful solvable linear group has index at most n² (n²)!. -/
theorem index_center_le_of_scalar_normals
    (ρ : G →* Module.End K V) (hρ : Function.Injective ρ)
    (hscalar : ∀ H : Subgroup G, H.Normal → IsMulCommutative H →
      ∀ z ∈ H, ∃ a : K, ρ z = a • (1 : Module.End K V)) :
    (center G).index ≤ (Module.finrank K V)^2 * ((Module.finrank K V)^2).factorial := by
  obtain ⟨hcentral, χ, hχ, hχscalar⟩ := scalar_center_data ρ hρ hscalar
  obtain ⟨N, hnormal, _, hcomm, hcentralizer⟩ :=
    exists_normal_centralizer_eq_center hcentral
  letI : N.Normal := hnormal
  have hdim := central_relIndex_le_finrank_sq N hcomm hcentralizer ρ χ hχ hχscalar
  have hker := centralActionKernel_relIndex_le N hcentralizer χ hχ
  have hperm : (centralActionKernel N).index ≤ ((center G).relIndex N).factorial :=
    centralActionKernel_index_le_factorial N
  rw [← Subgroup.relIndex_mul_index (center_le_centralActionKernel N)]
  exact Nat.mul_le_mul (hker.trans hdim) (hperm.trans (Nat.factorial_le hdim))

end Q473.GroupTheory
