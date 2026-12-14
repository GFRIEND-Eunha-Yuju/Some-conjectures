import Mathlib

/-!
Section 3 of Q472. Both integer actions extend to one number field by
splitting the product of their characteristic polynomials over the rationals.
The extended action recovers the original integer iterates coordinatewise.
-/

namespace Q472.Spectrum.FieldData

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extension of an integer matrix action to a characteristic-zero field. -/
noncomputable def operator {K : Type*} [Field K] [CharZero K]
    (A : Matrix ι ι ℤ) : Module.End K (ι → K) :=
  (A.map (Int.castRingHom K)).toLin'

/-- One splitting field for both actions. -/
noncomputable abbrev commonField (A B : Matrix ι ι ℤ) :=
  Polynomial.SplittingField ((A.charpoly * B.charpoly).map (Int.castRingHom ℚ))

instance commonField_numberField (A B : Matrix ι ι ℤ) :
    NumberField (commonField A B) :=
  NumberField.of_module_finite ℚ (commonField A B)

theorem operator_charpoly {K : Type*} [Field K] [CharZero K] (A : Matrix ι ι ℤ) :
    (operator (K := K) A).charpoly = A.charpoly.map (Int.castRingHom K) := by
  rw [operator, Matrix.charpoly_toLin', Matrix.charpoly_map]

/-- Each factor splits since the product splits and both factors are monic. -/
theorem operator_splits (A B : Matrix ι ι ℤ) :
    (operator (K := commonField A B) A).charpoly.Splits ∧
    (operator (K := commonField A B) B).charpoly.Splits := by
  have hs : (((A.charpoly * B.charpoly).map (Int.castRingHom ℚ)).map
      (algebraMap ℚ (commonField A B))).Splits :=
    Polynomial.SplittingField.splits _
  have hi : (algebraMap ℚ (commonField A B)).comp (Int.castRingHom ℚ) =
      Int.castRingHom (commonField A B) := Subsingleton.elim _ _
  rw [Polynomial.map_map, hi] at hs
  rw [operator_charpoly, operator_charpoly]
  apply (Polynomial.splits_mul
    (A.charpoly_monic.map (Int.castRingHom (commonField A B))).ne_zero
    (B.charpoly_monic.map (Int.castRingHom (commonField A B))).ne_zero).mp
  rw [← Polynomial.map_mul]
  exact hs

/-- Scalar extension commutes with every iterate, including the initial point. -/
theorem operator_pow_apply {K : Type*} [Field K] [CharZero K]
    (A : Matrix ι ι ℤ) (n : ℕ) (x : ι → ℤ) :
    ((operator (K := K) A) ^ n) (fun i => (x i : K)) =
      fun i => (((A ^ n).mulVec x i : ℤ) : K) := by
  have hpow : (A ^ n).map (Int.castRingHom K) = (A.map (Int.castRingHom K)) ^ n := by
    simpa only [RingHom.mapMatrix_apply] using map_pow (Int.castRingHom K).mapMatrix A n
  rw [operator, ← Matrix.toLin'_pow, ← hpow, Matrix.toLin'_apply]
  funext i
  simp [Matrix.mulVec, dotProduct]

end Q472.Spectrum.FieldData
