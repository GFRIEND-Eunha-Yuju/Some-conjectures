import Q476.GeomChartField
import Q476.GeomSmoothDVR

namespace Q476.GenericSmoothValuation

/-- At a prime the local residue field is the fraction field of the quotient. -/
theorem trdeg_residueField (L : Type*) {A : Type*} [Field L] [CommRing A]
    [Algebra L A] (p : Ideal A) [p.IsPrime] :
    Algebra.trdeg L p.ResidueField = Algebra.trdeg L (A ⧸ p) := by
  have e := (FractionRing.algEquiv (A ⧸ p) p.ResidueField).restrictScalars L
  exact e.trdeg_eq.symm.trans (GeomChartField.trdeg_fractionRing L (A ⧸ p))

variable (L : Type*) {A : Type*} [Field L] [CharZero L] [CommRing A] [IsDomain A]
    [Algebra L A]

/-- Smoothness at the given prime suffices for the local calculation. -/
theorem dvr_of_local [Algebra.EssFiniteType L A] (p : Ideal A) [p.IsPrime]
    [Algebra.IsSmoothAt L p]
    (ht : Algebra.trdeg L A = 2) (hp : Algebra.trdeg L (A ⧸ p) = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  have : IsScalarTower L (Localization.AtPrime p) (FractionRing A) :=
    IsScalarTower.to₁₃₄ L A (Localization.AtPrime p) (FractionRing A)
  exact GeomSmoothDVR.dvr L (Localization.AtPrime p) (FractionRing A)
    ((GeomChartField.trdeg_fractionRing L A).trans ht)
    ((trdeg_residueField L p).trans hp)

theorem valuation_of_local [Algebra.EssFiniteType L A] (p : Ideal A) [p.IsPrime]
    [Algebra.IsSmoothAt L p]
    (ht : Algebra.trdeg L A = 2) (hp : Algebra.trdeg L (A ⧸ p) = 1) :
    ValuationRing (Localization.AtPrime p) := by
  have := dvr_of_local L p ht hp
  infer_instance

variable [Algebra.FiniteType L A] [Algebra.FormallySmooth L A]

theorem dvr_atPrime (p : Ideal A) [p.IsPrime]
    (ht : Algebra.trdeg L A = 2) (hp : Algebra.trdeg L (A ⧸ p) = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) :=
  dvr_of_local L p ht hp

/-- The local valuation used in the restriction-degree estimate on a smooth chart. -/
theorem valuation_atPrime (p : Ideal A) [p.IsPrime]
    (ht : Algebra.trdeg L A = 2) (hp : Algebra.trdeg L (A ⧸ p) = 1) :
    ValuationRing (Localization.AtPrime p) :=
  valuation_of_local L p ht hp

end Q476.GenericSmoothValuation
