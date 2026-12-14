import Mathlib
import Q473.Group.Weights

/-!
# Joint weight spaces for a normal subgroup

In the nonscalar case a joint weight gives a nonzero proper subspace.
The translates of a weight vector realize all conjugate weights.
-/

namespace Q473.GroupTheory

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

/-- The simultaneous eigenspace of the restriction to a subgroup. -/
noncomputable def weightSpace (ρ : G →* Module.End K V) (A : Subgroup G)
    (χ : A → K) : Submodule K V :=
  ⨅ a : A, (ρ a).eigenspace (χ a)

theorem mem_weightSpace_iff (ρ : G →* Module.End K V) (A : Subgroup G)
    (χ : A → K) (v : V) :
    v ∈ weightSpace ρ A χ ↔ ∀ a : A, ρ a v = χ a • v := by
  simp only [weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- A nonzero eigenvector and a nonscalar operator exclude both trivial spaces. -/
theorem weightSpace_nontrivial_proper (ρ : G →* Module.End K V) (A : Subgroup G)
    (χ : A → K) (v : V) (hv : v ≠ 0)
    (heig : ∀ a : A, ρ a v = χ a • v)
    (hproper : ∃ g ∈ A, ∀ c : K, ρ g ≠ c • (1 : Module.End K V)) :
    weightSpace ρ A χ ≠ ⊥ ∧ weightSpace ρ A χ ≠ ⊤ := by
  constructor
  · intro h
    have hvW := (mem_weightSpace_iff ρ A χ v).mpr heig
    rw [h, Submodule.mem_bot] at hvW
    exact hv hvW
  · intro h
    obtain ⟨g, hg, hg'⟩ := hproper
    apply hg' (χ ⟨g, hg⟩)
    apply LinearMap.ext
    intro w
    have hw : w ∈ weightSpace ρ A χ := by rw [h]; exact Submodule.mem_top
    exact (mem_weightSpace_iff ρ A χ w).mp hw ⟨g, hg⟩

/-- The conjugate weight evaluated on the normal subgroup. -/
def conjugateWeight (A : Subgroup G) [A.Normal] (χ : A → K) (g : G) : A → K :=
  fun a => χ (MulAut.conjNormal g⁻¹ a)

theorem conjugateWeight_apply (A : Subgroup G) [N : A.Normal] (χ : A → K)
    (g : G) (a : A) :
    conjugateWeight A χ g a =
      χ ⟨g⁻¹ * (a : G) * g, N.conj_mem' a a.property g⟩ := by
  unfold conjugateWeight
  apply congrArg χ
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply, inv_inv]

/-- Translation of an eigenvector conjugates its weight. -/
theorem conjugateWeight_eigen (ρ : G →* Module.End K V) (A : Subgroup G) [A.Normal]
    (χ : A → K) (v : V) (heig : ∀ a : A, ρ a v = χ a • v)
    (g : G) (a : A) :
    ρ a (ρ g v) = conjugateWeight A χ g a • ρ g v := by
  have hag : (a : G) * g = g * (MulAut.conjNormal g⁻¹ a : G) := by
    simp only [MulAut.conjNormal_apply, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  calc
    ρ a (ρ g v) = ρ ((a : G) * g) v := by rw [map_mul, Module.End.mul_apply]
    _ = ρ g (ρ (MulAut.conjNormal g⁻¹ a : G) v) := by
      rw [hag, map_mul, Module.End.mul_apply]
    _ = conjugateWeight A χ g a • ρ g v := by
      simpa only [conjugateWeight, map_smul] using
        congrArg (ρ g) (heig (MulAut.conjNormal g⁻¹ a))

/-- The stabilizer of the weight preserves its simultaneous eigenspace. -/
theorem weightSpace_stable (ρ : G →* Module.End K V) (A : Subgroup G) [A.Normal]
    (χ : A → K) (g : G) (h : ∀ a : A, conjugateWeight A χ g a = χ a) :
    ∀ w ∈ weightSpace ρ A χ, ρ g w ∈ weightSpace ρ A χ := by
  intro w hw
  apply (mem_weightSpace_iff ρ A χ _).mpr
  intro a
  rw [conjugateWeight_eigen ρ A χ w ((mem_weightSpace_iff ρ A χ w).mp hw) g a, h a]

/-- Distinct conjugates occur on nonzero translates, so their number is bounded. -/
theorem conjugateWeight_natCard_le [FiniteDimensional K V]
    (ρ : G →* Module.End K V) (A : Subgroup G) [A.Normal] (χ : A → K)
    (v : V) (hv : v ≠ 0) (heig : ∀ a : A, ρ a v = χ a • v) :
    Nat.card (Set.range (conjugateWeight A χ)) ≤ Module.finrank K V := by
  classical
  have hex : ∀ ψ : Set.range (conjugateWeight A χ),
      ∃ w : V, w ≠ 0 ∧ ∀ a : A, ρ a w = ψ.val a • w := by
    rintro ⟨_, g, rfl⟩
    refine ⟨ρ g v, ?_, conjugateWeight_eigen ρ A χ v heig g⟩
    intro hz
    apply hv
    calc
      v = ρ (g⁻¹ * g) v := by rw [inv_mul_cancel, map_one, Module.End.one_apply]
      _ = 0 := by rw [map_mul, Module.End.mul_apply, hz, map_zero]
  choose w hw heigenw using hex
  have hind : LinearIndependent K w :=
    linearIndependent_of_joint_eigenvectors (fun a : A => ρ a)
      Subtype.val w Subtype.val_injective hw (fun a ψ => heigenw ψ a)
  simpa only [Nat.card, Cardinal.toNat_natCast] using
    Cardinal.toNat_le_toNat hind.cardinalMk_le_finrank Cardinal.natCast_lt_aleph0

end Q473.GroupTheory
