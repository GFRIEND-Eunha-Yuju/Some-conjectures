import Mathlib

/-! Finiteness of the normalization of an affine integral scheme of finite
type over a characteristic-zero field. The ring argument applies in all
dimensions. -/

namespace Q476.CurveFiniteNormalization

/-- A finite domain extension of a normal Noetherian domain in characteristic
zero has finite normalization. The fraction field extension is finite and
separable. Its trace pairing bounds the integral closure over the base. -/
theorem finite_over_normal_base (A R : Type*) [CommRing A] [IsDomain A]
    [CharZero A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing R] [IsDomain R] [Algebra A R]
    [Module.IsTorsionFree A R] [Module.Finite A R] :
    Module.Finite R (integralClosure R (FractionRing R)) := by
  let _ : Algebra (FractionRing A) (FractionRing R) := FractionRing.liftAlgebra A _
  have := FractionRing.isScalarTower_liftAlgebra A (FractionRing R)
  have : FiniteDimensional (FractionRing A) (FractionRing R) := inferInstance
  have : Algebra.IsIntegral A (integralClosure R (FractionRing R)) :=
    Algebra.IsIntegral.trans R
  have : IsIntegralClosure (integralClosure R (FractionRing R)) A (FractionRing R) :=
    IsIntegralClosure.of_isIntegrallyClosedIn
  have base : IsNoetherian A (integralClosure R (FractionRing R)) :=
    IsIntegralClosure.isNoetherian A (FractionRing A) (FractionRing R) _
  have : IsNoetherian R (integralClosure R (FractionRing R)) :=
    isNoetherian_of_tower A base
  exact Module.IsNoetherian.finite R _

/-- Noether normalization gives a finite injective map from a polynomial
ring. Normality and the Noetherian property are needed only on this base. -/
theorem finite (k R : Type*) [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] :
    Module.Finite R (integralClosure R (FractionRing R)) := by
  obtain ⟨n, f, injective, finiteMap⟩ := exists_finite_inj_algHom_of_fg k R
  let _ : Algebra (MvPolynomial (Fin n) k) R := f.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin n) k) R := finiteMap
  have : Module.IsTorsionFree (MvPolynomial (Fin n) k) R :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr injective
  exact finite_over_normal_base (MvPolynomial (Fin n) k) R

/-- Affine charts may use a common function field instead of separate
quotient constructions of the fraction field. -/
theorem finite_in_fraction_field (k R L : Type*) [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field L] [Algebra R L] [IsFractionRing R L] :
    Module.Finite R (integralClosure R L) := by
  have := finite k R
  exact Module.Finite.equiv (FractionRing.algEquiv R L).mapIntegralClosure.toLinearEquiv

/-- Transport the finite module structure to any chart identified by the
integral closure universal property. -/
theorem finite_of_isIntegralClosure (k R L C : Type*) [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field L] [Algebra R L] [IsFractionRing R L] [CommRing C]
    [Algebra R C] [Algebra C L] [IsScalarTower R C L] [IsIntegralClosure C R L] :
    Module.Finite R C := by
  have := finite_in_fraction_field k R L
  exact Module.Finite.equiv (IsIntegralClosure.equiv R (integralClosure R L) L C).toLinearEquiv

end Q476.CurveFiniteNormalization
