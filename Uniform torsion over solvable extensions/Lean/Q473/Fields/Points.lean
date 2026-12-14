import Q473.Fields.Assembly
import Q473.Fields.Open
import Q473.Fields.Restriction

/-! Solvable rational points of discrete Galois sets and change of base field. -/

namespace Q473.Fields

variable (K : Type*) [Field K]

/-- For any point with open stabilizer, being fixed over the union gives
fixation by an actual derived group at some finite stage. -/
theorem exists_derived_fixes_of_open [CharZero K] {X : Type*}
    [MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) X] (x : X)
    (ho : IsOpen {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K | σ • x = x})
    (hx : ∀ σ ∈ (solvableClosure K).fixingSubgroup, σ • x = x) :
    ∃ h, ∀ σ ∈ Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h,
      σ • x = x := by
  obtain ⟨h, hh⟩ := exists_level_fixing_of_open K ho hx
  exact ⟨h, fun σ hσ => hh σ (derivedSeries_le_layer_fixingSubgroup K h hσ)⟩

/-- Fixation at depth h persists at the same depth after any extension
of the base in the chosen algebraic closure. -/
theorem layer_fixes_after_base_change (E : IntermediateField K (AlgebraicClosure K))
    {X : Type*} [MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) X]
    (h : ℕ) (x : X) (hx : ∀ σ ∈ (solvableLayer K h).fixingSubgroup, σ • x = x) :
    ∀ σ ∈ Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[E] AlgebraicClosure K) h,
      restrictGal K E (AlgebraicClosure K) σ • x = x := by
  apply derived_fixes_of_tower K E (AlgebraicClosure K)
  exact fun σ hσ => hx σ (derivedSeries_le_layer_fixingSubgroup K h hσ)

end Q473.Fields
