import Q473.CountBridge.SchemeHeightScalars
import Q473.HeightBridge.HyperplaneCoordinateFrame
import Q473.HeightBridge.HyperplaneInjection

/-!
# The Hilbert polynomial of one coordinate hyperplane

The only section theorem used here concerns the powers of the hyperplane
bundle on the fixed Cartier divisor. Its sections are given by local lifts
in the function field modulo the full stalk ideals. The statement does
not depend on an auxiliary finite cover or choices of differentials.
-/

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

section

variable {k D : Type} [Field k] (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)] [IsIntegral (Proj (quotientPieces I))]

local notation "Y" => Proj (quotientPieces I)

private theorem quotientAlgebra_eq (z : Y ⟶ ptSpec k) (hc : CorrectScalars I z)
    [a : Algebra k (Y).functionField]
    (scalar : algebraMap k (Y).functionField =
      (SchemePoints.sectionScalar z ⊤ ≫ (Y).germToFunctionField ⊤).hom)
    (i : D) [Nonempty (coordinateOpen I i)] :
    a = ChartDomain.fieldAlgebra (quotientStructure I) := by
  have e : SchemePoints.sectionScalar z (coordinateOpen I i) =
      SchemePoints.sectionScalar (quotientStructure I) (coordinateOpen I i) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    apply coordinateSection_injective I i
    exact (hc i c).trans ((quotientStructure_scalars I i c).symm)
  apply Algebra.algebra_ext
  intro c
  change algebraMap k (Y).functionField c =
    (ChartDomain.fieldScalar (quotientStructure I)).hom c
  rw [scalar, ChartDomain.sectionScalar_germ,
    ← ChartDomain.sectionScalar_germ z (coordinateOpen I i), e,
    ChartDomain.sectionScalar_germ]

end

/-- For a projective integral scheme of dimension n+1 in characteristic
zero, every coordinate hyperplane missing the generic point has finite
twisted section spaces, eventually of polynomial dimension of degree ≤ n.
The dimension of the variety is measured by its generic differentials. -/
def CoordinateHyperplaneHilbert : Prop :=
  ∀ {k D : Type} [Field k] [NumberField k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))],
    I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k) →
    letI := ChartDomain.fieldAlgebra (quotientStructure I)
    ∀ (n : ℕ), Module.finrank (Proj (quotientPieces I)).functionField
      Ω[(Proj (quotientPieces I)).functionField⁄k] = n + 1 →
    ∀ (i : D) [Nonempty (coordinateOpen I i)],
      HyperplaneGerms.Hilbert k (ChartRings.stalkRing (Proj (quotientPieces I)))
        (ChartRings.constants_of_base (quotientStructure I)) (hyperplaneCoordinate I i) n

theorem projectiveHyperplaneTheorems_of_intrinsic (serre : CoordinateHyperplaneHilbert) :
    ProjectiveHyperplaneTheorems := by
  intro k D _ _ _ _ I _ _ z hI _ hc a scalar
  letI := ChartDomain.fieldCharZero z
  intro n b i _ A _ _ opens j _ _ cover sub L chart overlap hH σ hσ
  have ha := quotientAlgebra_eq I z hc scalar i
  subst a
  letI := ChartDomain.fieldAlgebra (quotientStructure I)
  have rank : Module.finrank (Proj (quotientPieces I)).functionField
      Ω[(Proj (quotientPieces I)).functionField⁄k] = n + 1 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  refine L.hyperplane_bound_of_germs σ (ChartRings.stalkRing (Proj (quotientPieces I)))
    (ChartRings.constants_of_base (quotientStructure I)) (hyperplaneCoordinate I i)
    (fun a => (opens a : Set (Proj (quotientPieces I)))) hσ
    (hyperplaneCoordinate_ne I i) (fun a => (opens a).isOpen) cover chart overlap ?_
    n (serre I hI n rank i)
  intro a p hp
  rw [hH]
  exact hyperplaneCoordinate_units I i p (j a) (sub a hp)

end Q473.CountBridge
