import Q473.CountBridge.ProjectiveSpread
import Q473.HeightBridge.ChartCoordinates
import Q473.CountBridge.Dominant

open AlgebraicGeometry CategoryTheory Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

/-- The structure morphism sends constants to constants on each D₊(Xᵢ). -/
def CorrectScalars {k : Type} [Field k] {D : Type}
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    (z : Proj (quotientPieces I) ⟶ ptSpec k) : Prop :=
  ∀ (i : D) (c : k),
    coordinateSection I i ((SchemePoints.sectionScalar z (coordinateOpen I i)).hom c) =
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (MvPolynomial.C c))

def QuotientCharts : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {D : Type} [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))] (z : Proj (quotientPieces I) ⟶ ptSpec k),
    I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k) →
    Smooth z → 0 < topologicalKrullDim (Proj (quotientPieces I)) →
    CorrectScalars I z → StandardProjectiveData z

theorem dense_sections_iso {X Y S : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    (e : X ≅ Y) (h : e.hom ≫ y = x) :
    Dense (sectionPoints x) ↔ Dense (sectionPoints y) := by
  refine ⟨dense_sectionPoints_dominant x y e.hom h,
    dense_sectionPoints_dominant y x e.inv ?_⟩
  rw [← h, e.inv_hom_id_assoc]

end Q473.CountBridge
