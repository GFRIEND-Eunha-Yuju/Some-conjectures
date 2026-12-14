import Mathlib

/-! Stability of reductions and an explicit description of the lattice in §6. -/

namespace Q473.Limit

/-- A stable set for one subgroup gives a stable preimage of its reduction
for any other subgroup with the same reduced image. -/
theorem stable_saturation_of_map_eq {G K : Type*} [Group G] [Group K]
    {X Y : Type*} [SMul G X] [SMul K Y] (L J : Subgroup G) (ρ : G →* K)
    (hmap : J.map ρ = L.map ρ) (π : X → Y) (heqv : ∀ g x, π (g • x) = ρ g • π x)
    (S : Set X) (hstable : ∀ g ∈ L, Set.MapsTo (g • ·) S S) :
    ∀ g ∈ J, Set.MapsTo (g • ·) (π ⁻¹' (π '' S)) (π ⁻¹' (π '' S)) := by
  intro g hg x hx
  have hmem : ρ g ∈ L.map ρ := by
    rw [← hmap]
    exact Subgroup.mem_map_of_mem ρ hg
  obtain ⟨l, hl, hlg⟩ := Subgroup.mem_map.mp hmem
  change π x ∈ π '' S at hx
  obtain ⟨y, hy, hyx⟩ := hx
  change π (g • x) ∈ π '' S
  refine ⟨l • y, hstable l hl hy, ?_⟩
  rw [heqv, heqv, hlg, hyx]

open scoped Pointwise

/-- Reduction modulo a scalar power identifies the saturation of the integral
part of a subspace with its thickening inside the lattice. -/
theorem saturation_eq_thickening {k : ℕ} {V F : Type*} [Field F] [AddCommGroup V]
    [Module F V] {R : Type*} (T : Set V) (W : Submodule F V) (ℓ : F) (π : ↥T → R)
    (hπ : ∀ x y : ↥T, π x = π y ↔ ∃ t ∈ T, (x : V) = (y : V) + ℓ ^ k • t) :
    π ⁻¹' (π '' {t : ↥T | (t : V) ∈ W}) =
      (Subtype.val : ↥T → V) ⁻¹' (((W : Set V) ∩ T) + (ℓ ^ k) • T) := by
  apply Set.ext
  intro x
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_add]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨t, ht, hxy⟩ := (hπ x y).mp hyx.symm
    exact ⟨(y : V), ⟨hy, y.property⟩, ℓ ^ k • t,
      Set.mem_smul_set.mpr ⟨t, ht, rfl⟩, hxy.symm⟩
  · rintro ⟨y, ⟨hyW, hyT⟩, z, hz, hyz⟩
    obtain ⟨t, ht, rfl⟩ := Set.mem_smul_set.mp hz
    refine ⟨⟨y, hyT⟩, hyW, ?_⟩
    exact ((hπ x ⟨y, hyT⟩).mpr ⟨t, ht, hyz.symm⟩).symm

end Q473.Limit
