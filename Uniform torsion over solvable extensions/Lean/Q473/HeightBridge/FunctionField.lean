import Mathlib

/-!
# Function fields of affine models over number fields

Finite generation gives a surjection from a countable polynomial ring.
Passing to fractions preserves countability and gives an essentially
finite type extension of the rational numbers.
-/

namespace Q473.Height

/-- The monomials and then the coefficient families both have finite support. -/
theorem countable_finiteType_algebra (A B : Type*) [CommRing A] [CommRing B]
    [Countable A] [Algebra A B] [h : Algebra.FiniteType A B] : Countable B := by
  obtain ⟨s, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  letI : Countable (MvPolynomial {i // i ∈ s} A) :=
    Countable.of_equiv (({i // i ∈ s} →₀ ℕ) →₀ A) AddMonoidAlgebra.coeffEquiv.symm
  exact hf.countable

/-- Characteristic zero descends from the injective map of the ground field. -/
theorem functionField_charZero (k F : Type*) [Field k] [NumberField k]
    [Field F] [Algebra k F] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap k F).injective

/-- Every function is represented by a pair of elements of the affine ring. -/
theorem functionField_countable (k R F : Type*) [Field k] [NumberField k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Field F] [Algebra R F] [IsFractionRing R F] : Countable F := by
  letI : Countable k := countable_finiteType_algebra ℚ k
  letI : Countable R := countable_finiteType_algebra k R
  have h : Function.Surjective (fun p : R × R =>
      algebraMap R F p.1 / algebraMap R F p.2) := by
    intro z
    obtain ⟨x, y, _, hxy⟩ := IsFractionRing.div_surjective R z
    exact ⟨(x, y), hxy⟩
  exact h.countable

/-- Compose the finite ground extension, the finite type affine algebra,
and its localization. The two ring homomorphisms from ℚ coincide. -/
theorem functionField_essFiniteType (k R F : Type*) [Field k] [NumberField k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    [Algebra k F] [IsScalarTower k R F] : Algebra.EssFiniteType ℚ F := by
  letI : Algebra.EssFiniteType R F :=
    Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors R)
  letI : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k R F
  letI : IsScalarTower ℚ k F :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.EssFiniteType.comp ℚ k F

end Q473.Height
