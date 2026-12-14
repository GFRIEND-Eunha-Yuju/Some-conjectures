import Mathlib

/-! The derived-length test for an actual Galois subextension, with no
finiteness assumption on the ambient extension. -/

namespace Q473.Fields

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  (E : IntermediateField K Ω) [IsGalois K E] {h : ℕ}

/-- A Galois subextension of derived length at most `h` is fixed by
the `h`-th derived subgroup of the ambient automorphism group. -/
theorem derivedSeries_le_fixingSubgroup
    (hE : Subgroup.derivedSeries (E ≃ₐ[K] E) h = ⊥) :
    Subgroup.derivedSeries (Ω ≃ₐ[K] Ω) h ≤ E.fixingSubgroup := by
  rw [← E.restrictNormalHom_ker, ← Subgroup.map_eq_bot_iff]
  exact le_bot_iff.mp
    ((Subgroup.map_derivedSeries_le_derivedSeries
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) E) h).trans hE.le)

/-- For a Galois ambient extension the restriction is surjective, so the
fixed-field condition gives the same bound on the actual quotient. -/
theorem derivedSeries_eq_bot_of_le_fixingSubgroup [IsGalois K Ω]
    (hfix : Subgroup.derivedSeries (Ω ≃ₐ[K] Ω) h ≤ E.fixingSubgroup) :
    Subgroup.derivedSeries (E ≃ₐ[K] E) h = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) Ω) h,
    Subgroup.map_eq_bot_iff, E.restrictNormalHom_ker]
  exact hfix

theorem derivedSeries_eq_bot_iff_le_fixingSubgroup [IsGalois K Ω] :
    Subgroup.derivedSeries (E ≃ₐ[K] E) h = ⊥ ↔
    Subgroup.derivedSeries (Ω ≃ₐ[K] Ω) h ≤ E.fixingSubgroup :=
  ⟨derivedSeries_le_fixingSubgroup E, derivedSeries_eq_bot_of_le_fixingSubgroup E⟩

end Q473.Fields
