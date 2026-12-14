import Q473.CountBridge.ProjectivePresentation
import Q473.CountBridge.IntrinsicHilbert

/-! The fixed number field version of the height argument of Section 2. -/

open AlgebraicGeometry CategoryTheory Q473.Height
namespace Q473.CountBridge

set_option backward.isDefEq.respectTransparency.types false

/-- Non-density over a single number field uses the Jacobian estimate
only over this field, with all points and heights taken there. -/
theorem not_dense_of_fixed_jacobian {k : Type} [Field k] [NumberField k]
    (external : FixedRelativeJacobianAt k) (serre : CoordinateHyperplaneHilbert)
    {X : Scheme.{0}} (x : X ⟶ ptSpec k) (hp : ClosedProjective x)
    (g : SmoothGeneralType x) : ¬ Dense (sectionPoints x) := by
  obtain ⟨D, df, dn, I, grading, z, e, hI, scalars, he, gz⟩ := homogeneousModels x g hp
  let : Fintype D := df
  let : Nonempty D := dn
  let : GradedRing (quotientPieces I) := grading
  let : IsIntegral _ := gz.integral
  exact fun dense => not_dense_quotient_of_fixed_jacobian I external
    (projectiveHyperplaneTheorems_of_intrinsic serre) z hI scalars gz
    ((dense_sections_iso x z e he).mp dense)

/-- The fixed-field proposition and the coordinate hyperplane Hilbert
theorem suffice for weak Bombieri–Lang. -/
theorem weakLang_of_fixed_jacobian (external : FixedRelativeJacobian)
    (serre : CoordinateHyperplaneHilbert) : WeakLang := by
  intro k _ _ X x _ hp g
  exact not_dense_of_fixed_jacobian (external k) serre x hp g

end Q473.CountBridge
