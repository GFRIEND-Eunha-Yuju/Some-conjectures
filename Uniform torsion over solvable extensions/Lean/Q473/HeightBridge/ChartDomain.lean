import Q473.HeightBridge.AffineEvaluation

/-! Canonical scalar actions on an open chart and on its function field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473.Height.ChartDomain

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}
    (base : X ⟶ Spec (CommRingCat.of k))

/-- The ground field acts through pullback and restriction. -/
def chartAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  (SchemePoints.sectionScalar base U).hom.toAlgebra

theorem hscalar (U : X.Opens) :
    letI := chartAlgebra base U
    algebraMap k Γ(X, U) = (SchemePoints.sectionScalar base U).hom := by
  rfl

variable [IsIntegral X]

/-- Use the generic germ of the global pullback, independent of the chart. -/
def fieldScalar : CommRingCat.of k ⟶ X.functionField :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ base.appTop ≫
    X.presheaf.germ ⊤ (genericPoint X) trivial

def fieldAlgebra : Algebra k X.functionField :=
  (fieldScalar base).hom.toAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- Restricting before taking the generic germ gives the same map. -/
theorem sectionScalar_germ (U : X.Opens) [Nonempty U] :
    SchemePoints.sectionScalar base U ≫ X.germToFunctionField U = fieldScalar base := by
  rw [SchemePoints.sectionScalar, Category.assoc, Category.assoc,
    Scheme.germToFunctionField, X.presheaf.germ_res, fieldScalar]

set_option backward.isDefEq.respectTransparency false in
theorem scalarTower (U : X.Opens) [Nonempty U] :
    letI := chartAlgebra base U
    letI := fieldAlgebra base
    IsScalarTower k Γ(X, U) X.functionField := by
  letI := chartAlgebra base U
  letI := fieldAlgebra base
  apply IsScalarTower.of_algebraMap_eq'
  change (fieldScalar base).hom =
    (SchemePoints.sectionScalar base U ≫ X.germToFunctionField U).hom
  rw [sectionScalar_germ]

include base in
theorem fieldCharZero [CharZero k] : CharZero X.functionField := by
  letI := fieldAlgebra base
  exact charZero_of_injective_algebraMap (algebraMap k X.functionField).injective

/-- The function field is the fraction field of every nonempty affine chart. -/
theorem fractionRing (Y : Scheme.{u}) [IsIntegral Y] (U : Y.Opens) [Nonempty U]
    (hU : IsAffineOpen U) : IsFractionRing Γ(Y, U) Y.functionField :=
  functionField_isFractionRing_of_isAffineOpen Y U hU

end Q473.Height.ChartDomain
