import Mathlib

/-! Restriction to a larger base field inside a common overfield preserves
fixation at the same step of the derived series. -/

namespace Q473.Fields

section Groups

variable {G H : Type*} [Group G] [Group H]

theorem map_mem_derived (f : H →* G) {h : ℕ} {g : H}
    (hg : g ∈ Subgroup.derivedSeries H h) :
    f g ∈ Subgroup.derivedSeries G h :=
  Subgroup.map_derivedSeries_le_derivedSeries f h ⟨g, hg, rfl⟩

/-- Pull back the action along any homomorphism, including a subgroup inclusion. -/
theorem derived_fixes_pullback (f : H →* G) {X : Type*} [MulAction G X]
    {h : ℕ} {x : X} (fixed : ∀ g ∈ Subgroup.derivedSeries G h, g • x = x) :
    ∀ g ∈ Subgroup.derivedSeries H h, f g • x = x :=
  fun g hg => fixed (f g) (map_mem_derived f hg)

/-- The image of a fixed point under an equivariant change of space. -/
theorem derived_fixes_transport (f : H →* G) {X Y : Type*}
    [MulAction G X] [MulAction H Y] (u : X → Y)
    (equivariant : ∀ g x, u (f g • x) = g • u x)
    {h : ℕ} {x : X} (fixed : ∀ g ∈ Subgroup.derivedSeries G h, g • x = x) :
    ∀ g ∈ Subgroup.derivedSeries H h, g • u x = u x := by
  intro g hg
  rw [← equivariant, derived_fixes_pullback f fixed g hg]

end Groups

section Tower

variable (K L Ω : Type*) [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]

/-- Forgetting L-linearity preserves the underlying automorphism of Ω. -/
abbrev restrictGal : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[K] Ω) :=
  AlgEquiv.restrictScalarsHom K

@[simp] theorem restrictGal_apply (g : Ω ≃ₐ[L] Ω) (x : Ω) :
    restrictGal K L Ω g x = g x := rfl

theorem restrictGal_injective : Function.Injective (restrictGal K L Ω) :=
  AlgEquiv.restrictScalarsHom_injective K

theorem restrictGal_derived (h : ℕ) :
    (Subgroup.derivedSeries (Ω ≃ₐ[L] Ω) h).map (restrictGal K L Ω) ≤
      Subgroup.derivedSeries (Ω ≃ₐ[K] Ω) h :=
  Subgroup.map_derivedSeries_le_derivedSeries (restrictGal K L Ω) h

/-- Elementwise inclusion of the two fixed fields inside Ω. -/
theorem derived_fixes_field_of_tower {h : ℕ} {x : Ω}
    (fixed : ∀ g ∈ Subgroup.derivedSeries (Ω ≃ₐ[K] Ω) h, g x = x) :
    ∀ g ∈ Subgroup.derivedSeries (Ω ≃ₐ[L] Ω) h, g x = x :=
  fun g hg => fixed (restrictGal K L Ω g) (map_mem_derived (restrictGal K L Ω) hg)

/-- The same assertion for a geometric point in an arbitrary Galois set. -/
theorem derived_fixes_of_tower {X : Type*} [MulAction (Ω ≃ₐ[K] Ω) X]
    {h : ℕ} {x : X}
    (fixed : ∀ g ∈ Subgroup.derivedSeries (Ω ≃ₐ[K] Ω) h, g • x = x) :
    ∀ g ∈ Subgroup.derivedSeries (Ω ≃ₐ[L] Ω) h, restrictGal K L Ω g • x = x :=
  derived_fixes_pullback (restrictGal K L Ω) fixed

/-- In a representation the restricted homomorphism is the actual composite. -/
theorem derived_fixes_representation_of_tower {M X : Type*} [Monoid M] [MulAction M X]
    (ρ : (Ω ≃ₐ[K] Ω) →* M) {h : ℕ} {x : X}
    (fixed : ∀ g ∈ Subgroup.derivedSeries (Ω ≃ₐ[K] Ω) h, ρ g • x = x) :
    ∀ g ∈ Subgroup.derivedSeries (Ω ≃ₐ[L] Ω) h,
      (ρ.comp (restrictGal K L Ω)) g • x = x :=
  fun g hg => fixed (restrictGal K L Ω g) (map_mem_derived (restrictGal K L Ω) hg)

end Tower

end Q473.Fields
