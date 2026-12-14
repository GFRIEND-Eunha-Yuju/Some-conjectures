import Mathlib
import Q473.Group.Eigenline
import Q473.Group.Faithful
import Q473.Group.Restriction
import Q473.Group.ScalarBound
import Q473.Group.WeightSpace
import Q473.Group.WeightStabilizer

/-!
# A uniform line stabilizer for finite solvable linear groups

For the torsion application it suffices to preserve one line. The stabilizer
of one weight has index at most the dimension, and its weight space has
smaller dimension in the nonscalar case. This avoids semisimplicity.
-/

namespace Q473.GroupTheory

open scoped IsMulCommutative

universe u v

/-- A bound depending only on the dimension, valid in every characteristic. -/
def solvableLineBound : ℕ → ℕ
  | 0 => 0
  | n + 1 => max ((n+1)^2 * ((n+1)^2).factorial) ((n+1) * solvableLineBound n)

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Every finite solvable group acting linearly on a nonzero space of
dimension at most n has a subgroup of uniformly bounded index preserving a line. -/
theorem exists_eigenline_of_solvable (n : ℕ) :
    ∀ {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]
      {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
      (ρ : G →* Module.End K V), Module.finrank K V ≤ n →
      ∃ H : Subgroup G, H.index ≤ solvableLineBound n ∧
        ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, ρ g v = a • v := by
  classical
  induction n with
  | zero =>
    intro G _ _ _ V _ _ _ _ ρ hdim
    have hpos : 0 < Module.finrank K V := Module.finrank_pos
    exact (not_lt_of_ge hdim hpos).elim
  | succ n ih =>
    intro G _ _ _ V _ _ _ _ ρ hdim
    apply reduce_to_faithful ρ
    intro D _ _ _ π hπ
    by_cases hscalar : ∀ H : Subgroup D, H.Normal → IsMulCommutative H →
        ∀ z ∈ H, ∃ a : K, π z = a • (1 : Module.End K V)
    · have hindex := index_center_le_of_scalar_normals π hπ hscalar
      have hsquare : (Module.finrank K V)^2 ≤ (n + 1)^2 := Nat.pow_le_pow_left hdim 2
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨Subgroup.center D, ?_, v, hv, ?_⟩
      · rw [solvableLineBound]
        exact le_max_of_le_left (hindex.trans (Nat.mul_le_mul hsquare (Nat.factorial_le hsquare)))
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
      have hindex : (weightStabilizer A χ).index ≤ n + 1 :=
        (weightStabilizer_index_eq A χ).trans_le
          ((conjugateWeight_natCard_le π A χ v hv heigen).trans hdim)
      obtain ⟨S, hS, w, hw, hline⟩ := exists_eigenvector_of_restriction π
        (weightStabilizer A χ) (weightSpace π A χ)
        (fun g hg => weightSpace_stable π A χ g (mem_weightStabilizer_iff.mp hg))
        (solvableLineBound n) (fun τ => ih τ hsmaller)
      refine ⟨S, ?_, w, hw, hline⟩
      rw [solvableLineBound]
      exact le_max_of_le_right (hS.trans (Nat.mul_le_mul_right _ hindex))

end Q473.GroupTheory
