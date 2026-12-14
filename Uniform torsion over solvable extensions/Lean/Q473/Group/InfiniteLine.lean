import Mathlib
import Q473.Group.Conjugation
import Q473.Group.Eigenline
import Q473.Group.FiniteCenter
import Q473.Group.FiniteKernel
import Q473.Group.FiniteWeights
import Q473.Group.InfiniteFaithful
import Q473.Group.Maximal
import Q473.Group.ScalarCenter

/-! # Solvable groups preserve a line after restriction to finite index -/

namespace Q473.GroupTheory

open Subgroup
open scoped IsMulCommutative

universe u v

/-- In the scalar case, the quotient by the center is finite even when
the group is infinite. -/
theorem center_finiteIndex_of_scalar_normals
    {G K V : Type*} [Group G] [Group.IsSolvable G] [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (ρ : G →* Module.End K V) (hρ : Function.Injective ρ)
    (hscalar : ∀ H : Subgroup G, H.Normal → IsMulCommutative H →
      ∀ z ∈ H, ∃ a : K, ρ z = a • (1 : Module.End K V)) :
    (center G).FiniteIndex := by
  obtain ⟨hcentral, χ, hχ, hχscalar⟩ := scalar_center_data ρ hρ hscalar
  obtain ⟨N, hnormal, _, hcomm, hcentralizer⟩ :=
    exists_normal_centralizer_eq_center_of_solvable hcentral
  letI : N.Normal := hnormal
  letI := (finite_central_quotient_and_relIndex_le_sq N hcomm hcentralizer ρ χ hχ hχscalar).1
  letI := finite_centralActionKernel_quotient N hcentralizer χ hχ
  exact center_finiteIndex_of_centralActionKernel N

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Every solvable group acting linearly on a nonzero space of
dimension at most n has a subgroup of finite index preserving a line. -/
private theorem exists_finiteIndex_eigenline_of_solvable_aux (n : ℕ) :
    ∀ {G : Type u} [Group G] [Group.IsSolvable G]
      {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
      (ρ : G →* Module.End K V), Module.finrank K V ≤ n →
      ∃ H : Subgroup G, H.FiniteIndex ∧
        ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, ρ g v = a • v := by
  classical
  induction n with
  | zero =>
    intro G _ _ V _ _ _ _ ρ hdim
    have hpos : 0 < Module.finrank K V := Module.finrank_pos
    exact (not_lt_of_ge hdim hpos).elim
  | succ n ih =>
    intro G _ _ V _ _ _ _ ρ hdim
    apply reduce_to_faithful_finiteIndex ρ
    intro D _ _ π hπ
    by_cases hscalar : ∀ H : Subgroup D, H.Normal → IsMulCommutative H →
        ∀ z ∈ H, ∃ a : K, π z = a • (1 : Module.End K V)
    · have hindex := center_finiteIndex_of_scalar_normals π hπ hscalar
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨Subgroup.center D, hindex, v, hv, ?_⟩
      · intro g hg
        obtain ⟨a, ha⟩ := hscalar (Subgroup.center D) inferInstance inferInstance g hg
        exact ⟨a, by rw [ha] <;> rfl⟩
    · push_neg at hscalar
      obtain ⟨A, hnormal, hcomm, hproper⟩ := hscalar
      letI : A.Normal := hnormal
      letI : IsMulCommutative A := hcomm
      obtain ⟨v, χ, hv, heigen⟩ :=
        exists_eigencharacter_of_abelian_subgroup π A (fun g h => mul_comm g h)
      obtain ⟨hne, htop⟩ := weightSpace_nontrivial_proper π A χ v hv heigen hproper
      letI : Nontrivial (weightSpace π A χ) := Submodule.nontrivial_iff_ne_bot.mpr hne
      have hsmaller : Module.finrank K (weightSpace π A χ) ≤ n :=
        Nat.le_of_lt_succ ((Submodule.finrank_lt htop).trans_le hdim)
      exact exists_eigenvector_of_restriction_finiteIndex π
        (weightStabilizer A χ) (weightSpace π A χ)
        (fun g hg => weightSpace_stable π A χ g (mem_weightStabilizer_iff.mp hg))
        (weightStabilizer_finiteIndex π A χ v hv heigen)
        (fun τ => ih τ hsmaller)

/-- No topology on the group or the algebraically closed field is required. -/
theorem exists_finiteIndex_eigenline_of_solvable {G : Type u} [Group G] [Group.IsSolvable G]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (ρ : G →* Module.End K V) :
    ∃ H : Subgroup G, H.FiniteIndex ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, ρ g v = a • v :=
  exists_finiteIndex_eigenline_of_solvable_aux (Module.finrank K V) ρ le_rfl

end Q473.GroupTheory
