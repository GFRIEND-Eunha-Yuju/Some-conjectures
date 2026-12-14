import Q473.CountBridge.QuotientMap
import Q473.HeightBridge.QuotientCover

/-! The image of a homogeneous quotient is its projective zero locus. -/

namespace Q473.CountBridge
open AlgebraicGeometry CategoryTheory Q473.Height
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

variable {k D : Type} [Field k]

set_option backward.isDefEq.respectTransparency false in
/-- A relevant prime lifts to the quotient exactly when it contains the equations. -/
theorem mem_quotientProjMap_range (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)] (p : Proj (MvPolynomial.homogeneousSubmodule D k)) :
    p ∈ Set.range (quotientProjMap I) ↔ I ≤ p.asHomogeneousIdeal.toIdeal := by
  constructor
  · rintro ⟨y, rfl⟩ f hf
    change Ideal.Quotient.mk I f ∈ y.asHomogeneousIdeal.toIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact y.asHomogeneousIdeal.toIdeal.zero_mem
  · intro h
    obtain ⟨y, hy⟩ := quotient_projective_point I p h
    refine ⟨y, ProjectiveSpectrum.ext (HomogeneousIdeal.ext (SetLike.ext fun f => ?_))⟩
    exact not_iff_not.mp (hy f)

/-- For the ideal of one point, the points in the image are all its specializations. -/
theorem quotientProjMap_range (p : Proj (MvPolynomial.homogeneousSubmodule D k))
    [GradedRing (quotientPieces p.asHomogeneousIdeal.toIdeal)] :
    Set.range (quotientProjMap p.asHomogeneousIdeal.toIdeal) =
      closure ({p} : Set (Proj (MvPolynomial.homogeneousSubmodule D k))) := by
  refine Set.ext fun q => (mem_quotientProjMap_range _ q).trans ?_
  exact ProjectiveSpectrum.le_iff_mem_closure (𝒜 := MvPolynomial.homogeneousSubmodule D k) p q

theorem quotientProjMap_closure (p : Proj (MvPolynomial.homogeneousSubmodule D k))
    [GradedRing (quotientPieces p.asHomogeneousIdeal.toIdeal)] :
    closure (Set.range (quotientProjMap p.asHomogeneousIdeal.toIdeal)) =
      closure ({p} : Set (Proj (MvPolynomial.homogeneousSubmodule D k))) := by
  rw [quotientProjMap_range p, closure_closure]

end Q473.CountBridge
