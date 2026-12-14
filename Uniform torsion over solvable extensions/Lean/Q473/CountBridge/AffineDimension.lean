import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Spectrum.Prime.Topology

open AlgebraicGeometry

namespace Q473.CountBridge

universe u

/-- A finite set of algebra generators bounds the dimension of an affine scheme.
The zero algebra is allowed. -/
theorem exists_affine_dimension_bound (k R : Type u) [Field k] [CommRing R]
    [Algebra k R] [h : Algebra.FiniteType k R] :
    ∃ d : ℕ, topologicalKrullDim (Spec (CommRingCat.of R)) ≤ d := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  refine ⟨Nat.card (Fin n), ?_⟩
  change topologicalKrullDim (PrimeSpectrum R) ≤ _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  refine (ringKrullDim_le_of_surjective f.toRingHom hf).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]

end Q473.CountBridge
