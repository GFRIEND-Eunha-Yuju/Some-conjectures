import Q473.Division.ClosedField
import Q473.DepthBridge.QuotientDimension

/-! A finite étale closed subgroup is specified by its immersion and its
subfunctor of sections. All test schemes, including nonreduced ones, are allowed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {K : Type} [Field K] {A : AbelianVariety K} {Y : Over (Spec (.of K))}

/-- An immersed subfunctor is a subgroup exactly when the zero section and
differences factor through the immersion on every test scheme. -/
def SubgroupImmersion (j : Y ⟶ A.obj) : Prop :=
  ∀ T : Over (Spec (.of K)), (∃ z : T ⟶ Y, ClosedField.ambient j z = 0) ∧
    ∀ x y : T ⟶ Y, ∃ z : T ⟶ Y, ClosedField.ambient j z =
      ClosedField.ambient j x - ClosedField.ambient j y

/-- Existence and exactness of the algebraic quotient by a finite étale
closed subgroup. The geometric-point lifting and the universal property
are proved separately using base change and descent. -/
def FiniteEtaleQuotients : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (Y : Over (Spec (.of K))) (j : Y ⟶ A.obj),
    IsFinite Y.hom → Etale Y.hom → IsClosedImmersion j.left → SubgroupImmersion (A := A) j →
    ∃ (B : AbelianVariety K) (q : GroundMap A B),
      IsFinite (isogenyMap q).left ∧ Etale (isogenyMap q).left ∧
      Surjective (isogenyMap q).left ∧
      ∀ T (x : A.sections T), q.app T x = 0 ↔ ∃ y : T ⟶ Y, ClosedField.ambient j y = x

end Q473.Division
