import Q473.CountBridge.SchemeHeightQuotient
import Q473.HeightBridge.SmoothFrames

/-! Geometric inputs to the homogeneous quotient model, separated by theorem. -/

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- Local étale coordinates of a smooth integral variety, with the number
of coordinates specified by the dimension at the generic point. -/
def SmoothCoordinates : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
    (z : X ⟶ ptSpec k), Smooth z →
    ∀ [a : Algebra k X.functionField],
      algebraMap k X.functionField = (SchemePoints.sectionScalar z ⊤ ≫ X.germToFunctionField ⊤).hom →
      ∀ n, Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k] → EtaleCoordinateDifferentials z n

theorem smoothCoordinates : SmoothCoordinates := by
  intro k _ _ X _ z _ _ scalar n b
  exact etaleCoordinateDifferentials_of_smooth z scalar b

/-- Finiteness of sections of each power of the canonical bundle on a
smooth integral projective scheme, expressed in the function field. -/
def ProjectivePluricanonicalFinite : Prop :=
  ∀ {k D : Type} [Field k] [NumberField k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))] (z : Proj (quotientPieces I) ⟶ ptSpec k),
    I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k) → Smooth z → CorrectScalars I z →
    ∀ [a : Algebra k (Proj (quotientPieces I)).functionField],
      algebraMap k (Proj (quotientPieces I)).functionField =
        (SchemePoints.sectionScalar z ⊤ ≫ (Proj (quotientPieces I)).germToFunctionField ⊤).hom →
      ∀ n (b : Basis (Fin (n+1)) (Proj (quotientPieces I)).functionField
        Ω[(Proj (quotientPieces I)).functionField⁄k]),
        PluricanonicalFinite (X := Proj (quotientPieces I)) b

/-- On the hyperplane the dimensions of the powers of the
hyperplane bundle agree eventually with a polynomial of degree at most n. -/
def ProjectiveHyperplaneTheorems : Prop :=
  ∀ {k D : Type} [Field k] [NumberField k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))] (z : Proj (quotientPieces I) ⟶ ptSpec k),
    I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k) → Smooth z → CorrectScalars I z →
    ∀ [a : Algebra k (Proj (quotientPieces I)).functionField],
      algebraMap k (Proj (quotientPieces I)).functionField =
        (SchemePoints.sectionScalar z ⊤ ≫ (Proj (quotientPieces I)).germToFunctionField ⊤).hom →
      letI := ChartDomain.fieldCharZero z
      ∀ n (b : Basis (Fin (n+1)) (Proj (quotientPieces I)).functionField
        Ω[(Proj (quotientPieces I)).functionField⁄k]), QuotientHilbertInput I n

theorem quotientCharts_of_geometry
    (finite : ProjectivePluricanonicalFinite) (serre : ProjectiveHyperplaneTheorems) :
    QuotientCharts := by
  intro k _ _ D _ _ I _ _ z hI smooth positive hc
  refine ⟨scheme_nontrivial_of_positive _ positive, ?_⟩
  intro a scalar
  letI := ChartDomain.fieldCharZero z
  intro n b
  exact chartData_of_quotient I z hI hc scalar b
    (stalkDlog_of_smooth z scalar b)
    (finite I z hI smooth hc scalar n b) (serre I z hI smooth hc scalar n b)

end Q473.CountBridge
