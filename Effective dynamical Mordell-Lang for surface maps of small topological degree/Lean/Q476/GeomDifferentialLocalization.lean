import Mathlib

/-! The rank of the generic differential space is the dimension of the
cotangent fiber of a formally smooth local algebra with finite differentials. -/

namespace Q476.GeomDifferentialLocalization

open scoped TensorProduct
open IsLocalRing

/-- A single basis of a finite flat module over the local ring gives
bases indexed by the same type after both field extensions of scalars. -/
theorem flat_fiber_finrank (A M F : Type*) [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Flat A M]
    [Field F] [Algebra A F] :
    Module.finrank (ResidueField A) (ResidueField A ⊗[A] M) =
      Module.finrank F (F ⊗[A] M) := by
  letI : Module.Free A M := Module.free_of_flat_of_isLocalRing
  let basis := Module.Free.chooseBasis A M
  exact (Module.finrank_eq_card_basis (basis.baseChange (ResidueField A))).trans
    (Module.finrank_eq_card_basis (basis.baseChange F)).symm

/-- The fraction field is a localization, so formation of differentials
commutes with extension of scalars along this map. -/
theorem fiber_finrank_eq (k A F : Type*) [Field k] [CommRing A] [IsLocalRing A]
    [IsDomain A] [Algebra k A] [Algebra.FormallySmooth k A] [Module.Finite A Ω[A⁄k]]
    [Field F] [Algebra A F] [Algebra k F] [IsScalarTower k A F] [IsFractionRing A F] :
    Module.finrank (ResidueField A) (ResidueField A ⊗[A] Ω[A⁄k]) =
      Module.finrank F Ω[F⁄k] := by
  letI : Algebra.FormallyEtale A F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  exact (flat_fiber_finrank A Ω[A⁄k] F).trans
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A F).finrank_eq

theorem fiber_finrank (k A F : Type*) [Field k] [CommRing A] [IsLocalRing A]
    [IsDomain A] [Algebra k A] [Algebra.FormallySmooth k A] [Module.Finite A Ω[A⁄k]]
    [Field F] [Algebra A F] [Algebra k F] [IsScalarTower k A F] [IsFractionRing A F]
    (hF : Module.finrank F Ω[F⁄k] = 2) :
    Module.finrank (ResidueField A) (ResidueField A ⊗[A] Ω[A⁄k]) = 2 :=
  (fiber_finrank_eq k A F).trans hF

end Q476.GeomDifferentialLocalization
