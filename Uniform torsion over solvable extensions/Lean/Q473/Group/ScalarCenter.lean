import Mathlib

namespace Q473.GroupTheory

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

/-- Faithfulness detects central elements from their scalar action. -/
theorem le_center_of_scalar_action (ρ : G →* Module.End K V) (hρ : Function.Injective ρ)
    (H : Subgroup G) (hH : ∀ z ∈ H, ∃ a : K, ρ z = a • (1 : Module.End K V)) :
    H ≤ Subgroup.center G := by
  intro z hz
  obtain ⟨a, ha⟩ := hH z hz
  refine Subgroup.mem_center_iff.mpr fun g => hρ ?_
  rw [map_mul, map_mul, ha, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

variable [Nontrivial V]

/-- The scalars on the center give a faithful multiplicative character. -/
theorem exists_injective_character_of_scalar_center (ρ : G →* Module.End K V)
    (hρ : Function.Injective ρ)
    (hcenter : ∀ z : Subgroup.center G, ∃ a : K, ρ z = a • (1 : Module.End K V)) :
    ∃ χ : Subgroup.center G →* K, Function.Injective χ ∧
      ∀ z : Subgroup.center G, ρ z = χ z • (1 : Module.End K V) := by
  choose χ hχ using hcenter
  have hone : χ 1 = 1 := by
    apply smul_left_injective K (one_ne_zero : (1 : Module.End K V) ≠ 0)
    calc
      χ 1 • (1 : Module.End K V) = ρ 1 := (hχ 1).symm
      _ = (1 : K) • (1 : Module.End K V) := by rw [map_one, one_smul]
  have hmul : ∀ x y, χ (x * y) = χ x * χ y := by
    intro x y
    apply smul_left_injective K (one_ne_zero : (1 : Module.End K V) ≠ 0)
    calc
      χ (x * y) • (1 : Module.End K V) = ρ ((x : G) * (y : G)) := (hχ (x * y)).symm
      _ = (χ x * χ y) • (1 : Module.End K V) := by
        rw [map_mul, hχ x, hχ y, smul_mul_assoc, one_mul, smul_smul]
  refine ⟨{ toFun := χ, map_one' := hone, map_mul' := hmul }, ?_, hχ⟩
  intro x y hxy
  change χ x = χ y at hxy
  apply Subtype.ext
  apply hρ
  rw [hχ x, hχ y, hxy]

/-- The two inputs to the scalar case of the solvable linear group argument. -/
theorem scalar_center_data (ρ : G →* Module.End K V) (hρ : Function.Injective ρ)
    (hscalar : ∀ H : Subgroup G, H.Normal → IsMulCommutative H →
      ∀ z ∈ H, ∃ a : K, ρ z = a • (1 : Module.End K V)) :
    (∀ H : Subgroup G, H.Normal → IsMulCommutative H → H ≤ Subgroup.center G) ∧
    ∃ χ : Subgroup.center G →* K, Function.Injective χ ∧
      ∀ z : Subgroup.center G, ρ z = χ z • (1 : Module.End K V) := by
  constructor
  · exact fun H hn hc => le_center_of_scalar_action ρ hρ H (hscalar H hn hc)
  · exact exists_injective_character_of_scalar_center ρ hρ fun z =>
      hscalar (Subgroup.center G) inferInstance inferInstance z z.property

end Q473.GroupTheory
