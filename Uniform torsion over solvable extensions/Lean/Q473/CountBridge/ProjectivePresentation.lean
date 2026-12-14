import Q473.CountBridge.CanonicalModels
import Q473.CountBridge.QuotientBase
import Q473.CountBridge.QuotientClosed
import Q473.CountBridge.QuotientRange
import Q473.CountBridge.ReducedProjective

/-! The homogeneous prime at the generic point presents an integral
closed subscheme of projective space over its given ground field. -/

open AlgebraicGeometry CategoryTheory Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- The prime corresponding to the image of the generic point cuts out
the original reduced closed subscheme, including its map to the base. -/
theorem projectiveIdealPresentation : ProjectiveIdealPresentation := by
  intro k _ _ X _ x hp
  obtain ⟨n, i, c, hi, hc, hx⟩ := hp
  let p := i (genericPoint X)
  let I := p.asHomogeneousIdeal.toIdeal
  have hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k) :=
    p.asHomogeneousIdeal.isHomogeneous
  let : I.IsPrime := p.isPrime
  let := quotientPiecesGrading I hI
  let : IsClosedImmersion i := hi
  let := quotientProjMap_closed I
  let := reducedProj (quotientPieces I)
  obtain ⟨e, he⟩ := reduced_closed_iso i (quotientProjMap I)
    ((closure_range_generic i).trans (quotientProjMap_closure p).symm)
  refine ⟨n, I, hI, e, ?_⟩
  rw [← quotientProjMap_base I c hc, ← Category.assoc, he, hx]

/-- Standard homogeneous models with their scalar maps and general-type data. -/
theorem homogeneousModels : HomogeneousModels :=
  homogeneousModels_of_presentation projectiveIdealPresentation

end Q473.CountBridge
