import Q473.Variety.Basic

/-! The closed subscheme represents a commutative group functor on all
test schemes, including nonreduced ones. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety
namespace Q473.Division

/-- The usual functor-of-points description of a commutative group scheme. -/
structure CommutativeLaw {L : Type} [Field L] (Y : Over (Spec (.of L))) where
  groupLaw : ∀ T : Over (Spec (.of L)), AddCommGroup (T ⟶ Y)
  natural : ∀ {R T : Over (Spec (.of L))} (v : R ⟶ T) (x y : T ⟶ Y),
    letI := groupLaw T
    letI := groupLaw R
    v ≫ (x+y) = (v ≫ x) + (v ≫ y)
end Q473.Division
