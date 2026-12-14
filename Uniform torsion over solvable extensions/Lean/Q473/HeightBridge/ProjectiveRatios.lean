import Q473.HeightBridge.RatioSections
import Q473.HeightBridge.ChartAlgebra

/-! Regularity of ratios of the normalized projective coordinates. -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace Q473.Height

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {k D : Type} [Field k] (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)]

local notation "Y" => Proj (quotientPieces I)

def ratioSection (i j : D) : Γ(Y, coordinateOpen I i) :=
  (Proj.awayToSection (quotientPieces I) (Ideal.Quotient.mkₐ k I (X i))).hom
    (degreeOneRatio (quotientPieces I) (quotientPieces_mem I (isHomogeneous_X k i))
      (quotientPieces_mem I (isHomogeneous_X k j)))

set_option backward.isDefEq.respectTransparency false in
theorem ratioSection_spec (i j : D) :
    coordinateSection I i (ratioSection I i j) *
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (X i)) =
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (X j)) := by
  let b := Proj.basicOpenIsoAway (quotientPieces I) _
    (quotientPieces_mem I (isHomogeneous_X k i)) one_pos
  let r := degreeOneRatio (quotientPieces I) (quotientPieces_mem I (isHomogeneous_X k i))
    (quotientPieces_mem I (isHomogeneous_X k j))
  have he : b.inv (b.hom r) = r := by
    exact congrArg (fun l : CommRingCat.of (HomogeneousLocalization.Away
      (quotientPieces I) (Ideal.Quotient.mkₐ k I (X i))) ⟶ _ => l.hom r) b.hom_inv_id
  change (b.inv (b.hom r)).val * _ = _
  rw [he]
  exact degreeOneRatio_spec (quotientPieces I) _ _

variable [IsIntegral (Proj (quotientPieces I))] (i : D) [Nonempty (coordinateOpen I i)]

def genericRatio (j : D) : (Y).functionField :=
  algebraMap Γ(Y, coordinateOpen I i) (Y).functionField (ratioSection I i j)

theorem genericRatio_mul (j : D) [Nonempty (coordinateOpen I j)] (l : D) :
    genericRatio I i j * genericRatio I j l = genericRatio I i l :=
  genericAway_ratio_mul (quotientPieces I) (quotientPieces_mem I (isHomogeneous_X k i))
    (quotientPieces_mem I (isHomogeneous_X k j)) (quotientPieces_mem I (isHomogeneous_X k l))

variable [Algebra k Γ(Proj (quotientPieces I), coordinateOpen I i)]

theorem genericRatio_self : genericRatio I i i = 1 := by
  rw [genericRatio, coordinate_self I i (ratioSection I i) (ratioSection_spec I i), map_one]

theorem genericRatio_ne_zero (j : D) [Nonempty (coordinateOpen I j)] :
    genericRatio I i j ≠ 0 := by
  intro h
  have he := genericRatio_mul I i j i
  rw [h, zero_mul, genericRatio_self] at he
  exact zero_ne_one he

theorem genericRatio_regular (j l : D) (y : Y) (hy : y ∈ coordinateOpen I j) :
    genericRatio I i l / genericRatio I i j ∈ ChartRings.stalkRing Y y := by
  letI : Nonempty (coordinateOpen I j) := ⟨⟨y, hy⟩⟩
  rw [← genericRatio_mul I i j l, mul_div_cancel_left₀ _ (genericRatio_ne_zero I i j)]
  exact ChartRings.germ_mem Y (W := coordinateOpen I j) (ratioSection I j l) y hy

end Q473.Height
