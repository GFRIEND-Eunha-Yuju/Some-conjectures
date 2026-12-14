import Q473.CountBridge.GeneralTypeIso
import Q473.CountBridge.SchemeHeightScalars
import Q473.CountBridge.HomogeneousModels
import Q473.HeightBridge.QuotientGrading

noncomputable section
namespace Q473.CountBridge
open AlgebraicGeometry CategoryTheory Q473.Height
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

/-- Presentation of an integral closed subscheme of projective space by
a homogeneous ideal, with its canonical structural morphism. -/
def ProjectiveIdealPresentation : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
    (x : X ⟶ ptSpec k), ClosedProjective x →
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin (n+1)) k))
      (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k)),
      letI := quotientPiecesGrading I hI
      ∃ e : X ≅ Proj (quotientPieces I), e.hom ≫ quotientStructure I = x

theorem homogeneousModels_of_presentation (h : ProjectiveIdealPresentation) :
    HomogeneousModels := by
  intro k _ _ X x hx hp
  letI := hx.integral
  obtain ⟨n, I, hI, e, he⟩ := h x hp
  letI := quotientPiecesGrading I hI
  exact ⟨Fin (n+1), inferInstance, inferInstance, I, quotientPiecesGrading I hI,
    quotientStructure I, e, hI, quotientStructure_scalars I, he,
    smoothGeneralType_iso x _ e he hx⟩

end Q473.CountBridge
