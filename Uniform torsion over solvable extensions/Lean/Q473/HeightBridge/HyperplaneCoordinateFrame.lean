import Q473.HeightBridge.ProjectiveRatios
import Q473.HeightBridge.QuotientCover

/-! A coordinate frame for the hyperplane at each point of the projective quotient. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Q473.Height

set_option backward.isDefEq.respectTransparency.types false

variable {k D : Type} [Field k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]

local notation "Y" => Proj (quotientPieces I)

/-- Constants go into degree zero and then into the coordinate localization. -/
private def coordinateFrameAlgebra (i : D) : Algebra k Γ(Y, coordinateOpen I i) :=
  ((Proj.awayToSection (quotientPieces I) (Ideal.Quotient.mkₐ k I (MvPolynomial.X i))).hom.comp
    ((HomogeneousLocalization.fromZeroRingHom (quotientPieces I)
      (Submonoid.powers (Ideal.Quotient.mkₐ k I (MvPolynomial.X i)))).comp
        ((GradedRing.projZeroRingHom' (quotientPieces I)).comp
          (algebraMap k (MvPolynomial D k ⧸ I))))).toAlgebra

variable [IsIntegral (Proj (quotientPieces I))] (i : D) [Nonempty (coordinateOpen I i)]

/-- At a point choose a nonvanishing coordinate and divide it by the
fixed coordinate defining the hyperplane. -/
def hyperplaneCoordinate (p : Y) : (Y).functionField :=
  genericRatio I i (Classical.choose (exists_coordinateOpen I p))

theorem hyperplaneCoordinate_ne (p : Y) : hyperplaneCoordinate I i p ≠ 0 := by
  letI := coordinateFrameAlgebra I i
  have : Nonempty (coordinateOpen I (Classical.choose (exists_coordinateOpen I p))) :=
    ⟨⟨p, Classical.choose_spec (exists_coordinateOpen I p)⟩⟩
  exact genericRatio_ne_zero I i (Classical.choose (exists_coordinateOpen I p))

/-- A second nonvanishing coordinate changes the frame by a unit of the stalk. -/
theorem hyperplaneCoordinate_units (p : Y) (j : D) (h : p ∈ coordinateOpen I j) :
    genericRatio I i j / hyperplaneCoordinate I i p ∈ ChartRings.stalkRing Y p ∧
    hyperplaneCoordinate I i p / genericRatio I i j ∈ ChartRings.stalkRing Y p := by
  letI := coordinateFrameAlgebra I i
  exact ⟨genericRatio_regular I i _ j p (Classical.choose_spec (exists_coordinateOpen I p)),
    genericRatio_regular I i j (Classical.choose (exists_coordinateOpen I p)) p h⟩

/-- In the chosen frame the equation of the hyperplane is regular at the point. -/
theorem hyperplaneCoordinate_equation (p : Y) :
    1 / hyperplaneCoordinate I i p ∈ ChartRings.stalkRing Y p := by
  letI := coordinateFrameAlgebra I i
  have h := genericRatio_regular I i _ i p (Classical.choose_spec (exists_coordinateOpen I p))
  rw [genericRatio_self] at h
  exact h

end Q473.Height
