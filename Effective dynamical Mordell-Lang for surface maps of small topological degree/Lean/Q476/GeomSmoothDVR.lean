import Mathlib
import Q476.GeomDVR
import Q476.GeomDifferentialRank
import Q476.GeomDifferentialLocalization

/-!
# A smooth surface at the generic point of a curve

For an essentially finite type local domain over a field of characteristic
zero, formal smoothness and the two transcendence degrees suffice.
-/

namespace Q476.GeomSmoothDVR

open IsLocalRing

/-- In characteristic zero the algebraic extension over a transcendence
basis is separable. No finite generation is needed for the residue field. -/
theorem field_formallySmooth (k L : Type*) [Field k] [CharZero k] [Field L]
    [Algebra k L] : Algebra.FormallySmooth k L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  let F := IntermediateField.adjoin k (Set.range ((↑) : s → L))
  have : CharZero F := by
    constructor
    intro m n h
    have hbase : (m : k) = (n : k) := (algebraMap k F).injective
      (by simpa only [map_natCast] using h)
    exact Nat.cast_injective hbase
  have : Algebra.IsAlgebraic F L := hs.isAlgebraic_field
  have : Algebra.IsSeparable F L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

variable (k A F : Type*) [Field k] [CharZero k] [CommRing A] [IsLocalRing A]
  [IsDomain A] [Algebra k A] [Algebra.FormallySmooth k A]
  [Field F] [Algebra A F] [Algebra k F] [IsScalarTower k A F] [IsFractionRing A F]

theorem dvr_of_finite_differentials [IsNoetherianRing A] [Module.Finite A Ω[A⁄k]]
    (hF : Algebra.trdeg k F = 2) (hres : Algebra.trdeg k (ResidueField A) = 1) :
    IsDiscreteValuationRing A := by
  have : Algebra.FormallySmooth k (ResidueField A) :=
    field_formallySmooth k (ResidueField A)
  exact GeomDVR.dvr_of_finrank k A
    (GeomDifferentialLocalization.fiber_finrank k A F
      (GeomDifferentialRank.finrank_eq_two k F hF))
    (GeomDifferentialRank.finrank_eq_one k (ResidueField A) hres)

theorem dvr [Algebra.EssFiniteType k A]
    (hF : Algebra.trdeg k F = 2) (hres : Algebra.trdeg k (ResidueField A) = 1) :
    IsDiscreteValuationRing A := by
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  exact dvr_of_finite_differentials k A F hF hres

end Q476.GeomSmoothDVR
