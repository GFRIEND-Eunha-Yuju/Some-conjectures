import Q473.Group.Characters

/-!
# Finiteness of the action kernel modulo the center

Only the group on which the characters are evaluated needs to be finite.
-/

namespace Q473.GroupTheory

open scoped IsMulCommutative

/-- The quotient of the parameter group by the kernel indexes distinct
characters of a finite group, hence is finite by Dedekind independence. -/
theorem finite_quotient_ker_of_characters {A B Z : Type*} [Group A] [Group B] [CommGroup Z]
    [Finite B] (φ : A →* (B →* Z)) {F : Type*} [Field F]
    (χ : Z →* F) (hχ : Function.Injective χ) :
    Finite (A ⧸ φ.ker) := by
  classical
  letI := Fintype.ofFinite B
  have hinj : Function.Injective (fun a : A ⧸ φ.ker => χ.comp (QuotientGroup.kerLift φ a)) := by
    intro a b h
    apply QuotientGroup.kerLift_injective φ
    exact MonoidHom.ext fun x => hχ (DFunLike.congr_fun h x)
  exact ((linearIndependent_monoidHom B F).comp _ hinj).finite

/-- If `N` has finite image in the central quotient and the centralizer of `N`
in `G` is the center, the action kernel also has finite image in the quotient. -/
theorem finite_centralActionKernel_quotient {G : Type*} [Group G] (N : Subgroup G)
    [Finite (N ⧸ (Subgroup.center G).subgroupOf N)]
    (hN : Subgroup.centralizer (N : Set G) = Subgroup.center G)
    {F : Type*} [Field F] (χ : Subgroup.center G →* F) (hχ : Function.Injective χ) :
    Finite (centralActionKernel N ⧸ (Subgroup.center G).subgroupOf (centralActionKernel N)) := by
  have h := finite_quotient_ker_of_characters (centralCommutatorHom N) χ hχ
  rw [centralCommutatorHom_ker, hN] at h
  exact h

end Q473.GroupTheory
