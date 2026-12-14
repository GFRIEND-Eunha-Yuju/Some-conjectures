import Q473.CountBridge.IntrinsicHilbert
import Q473.HeightBridge.HyperplaneEquiv

/-! The section form of the Hilbert polynomial theorem applied to
the quotient sheaf O_X(dH)/O_X((d-1)H) on a projective scheme. -/

open AlgebraicGeometry CategoryTheory Module Q473.Height Q473.Height.HyperplaneGerms
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- Sections of the successive-twist quotient, with their usual scalar action. -/
noncomputable abbrev coordinateDivisorSections {k D : Type} [Field k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))] (i : D) [Nonempty (coordinateOpen I i)] (d : ℕ) :=
  letI := ChartDomain.fieldAlgebra (quotientStructure I)
  globalSections k (X := (Proj (quotientPieces I)).carrier)
    (ChartRings.stalkRing (Proj (quotientPieces I)))
    (ChartRings.constants_of_base (quotientStructure I)) (hyperplaneCoordinate I i) d

/-- The Hilbert polynomial and Serre vanishing for a coordinate Cartier
divisor. The dimension of the ambient integral variety over a number field
is the rank of its generic differentials. The divisor may have multiplicities.
See Stacks Project 02O6, 0BEM and 08AE. -/
def SerreHyperplaneHilbert : Prop :=
  ∀ {k D : Type} [Field k] [NumberField k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))],
    I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k) →
    letI := ChartDomain.fieldAlgebra (quotientStructure I)
    ∀ (n : ℕ), Module.finrank (Proj (quotientPieces I)).functionField
      Ω[(Proj (quotientPieces I)).functionField⁄k] = n + 1 →
    ∀ (i : D) [Nonempty (coordinateOpen I i)],
      (∀ d, FiniteDimensional k (coordinateDivisorSections I i d)) ∧
      ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧ ∃ start : ℕ, ∀ d : ℕ, start ≤ d →
        (Module.finrank k (coordinateDivisorSections I i d) : ℚ) = P.eval (d : ℚ)

private theorem extend_hilbert (P : Polynomial ℚ) (a d : ℕ)
    (h : (a : ℚ) = P.eval (d : ℚ)) :
    (a : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (d : ℝ) := by
  have e := congrArg (algebraMap ℚ ℝ) h
  rw [← Polynomial.eval_map_apply, map_natCast, map_natCast] at e
  exact e

theorem coordinateHyperplaneHilbert_of_serre (serre : SerreHyperplaneHilbert) :
    CoordinateHyperplaneHilbert := by
  intro k D _ _ _ _ I _ _ hI
  letI := ChartDomain.fieldAlgebra (quotientStructure I)
  intro n rank i _
  obtain ⟨finite, P, degree, start, eval⟩ := serre I hI n rank i
  let e := globalSectionsEquiv k (X := (Proj (quotientPieces I)).carrier)
    (ChartRings.stalkRing (Proj (quotientPieces I)))
    (ChartRings.constants_of_base (quotientStructure I)) (hyperplaneCoordinate I i)
  refine ⟨fun d => ?_, P.map (algebraMap ℚ ℝ), ?_, start, fun d hd => ?_⟩
  · let := finite d
    exact Module.Finite.of_injective (e d).symm.toLinearMap (e d).symm.injective
  · exact le_trans Polynomial.natDegree_map_le degree
  · rw [← (e d).finrank_eq]
    exact extend_hilbert P _ _ (eval d hd)

theorem projectiveHyperplaneTheorems_of_serre (serre : SerreHyperplaneHilbert) :
    ProjectiveHyperplaneTheorems :=
  projectiveHyperplaneTheorems_of_intrinsic (coordinateHyperplaneHilbert_of_serre serre)

end Q473.CountBridge
