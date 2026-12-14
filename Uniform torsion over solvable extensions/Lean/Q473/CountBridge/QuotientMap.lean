import Q473.HeightBridge.QuotientGrading
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! The graded quotient defines a morphism on all of the projective spectrum. -/

noncomputable section
namespace Q473.CountBridge
open AlgebraicGeometry CategoryTheory Q473.Height
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

variable {k D : Type} [Field k] (I : Ideal (MvPolynomial D k))

/-- Reduction modulo the equations preserves total degree. -/
def quotientGradedMap : MvPolynomial.homogeneousSubmodule D k →+*ᵍ quotientPieces I where
  toRingHom := (Ideal.Quotient.mkₐ k I).toRingHom
  map_mem h := quotientPieces_mem I h

theorem quotientGradedMap_surjective : Function.Surjective (quotientGradedMap I) :=
  Ideal.Quotient.mkₐ_surjective k I

variable [GradedRing (quotientPieces I)]

/-- Every positive-degree class has a representative of the same degree. -/
theorem quotientIrrelevant :
    HomogeneousIdeal.irrelevant (quotientPieces I) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule D k)).map
        (quotientGradedMap I) := by
  apply (HomogeneousIdeal.irrelevant_le (quotientPieces I)).mpr
  intro n hn x hx
  change x ∈ quotientPieces I n at hx
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  exact Ideal.mem_map_of_mem (quotientGradedMap I)
    (I := (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule D k)).toIdeal)
    (HomogeneousIdeal.mem_irrelevant_of_mem (MvPolynomial.homogeneousSubmodule D k) hn hf)

/-- The map to projective space induced by the quotient of the polynomial ring. -/
def quotientProjMap : Proj (quotientPieces I) ⟶ Proj (MvPolynomial.homogeneousSubmodule D k) :=
  Proj.map (quotientGradedMap I) (quotientIrrelevant I)

end Q473.CountBridge
