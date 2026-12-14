import Mathlib

/-!
The discriminant of a full independent family of algebraic integers is
the field discriminant times the square of an integer determinant.
This permits an upper estimate for the field discriminant from any
such family, without computing an integral basis in the algorithm.
-/

namespace Q472.Arithmetic.DiscrLower

open Module NumberField
open scoped nonZeroDivisors

theorem discr_le {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (y : Fin n → 𝓞 K) (hd : Module.finrank ℚ K = n)
    (hi : LinearIndependent ℚ (fun i => (y i : K))) :
    ((NumberField.discr K).natAbs : ℝ) ≤
      |(Algebra.discr ℚ (fun i => (y i : K)) : ℝ)| := by
  let v : Fin n → K := fun i => (y i : K)
  have hcard : Fintype.card (Fin n) = Module.finrank ℚ K := by
    rw [Fintype.card_fin, hd]
  let by' := basisOfLinearIndependentOfCardEqFinrank' v hi hcard
  have hn : Algebra.discr ℚ v ≠ 0 := by
    simpa only [by', coe_basisOfLinearIndependentOfCardEqFinrank'] using
      Algebra.discr_not_zero_of_basis ℚ by'
  let b : Basis (Fin n) ℤ (𝓞 K) :=
    (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv by')
  let c : Basis (Fin n) ℚ K :=
    b.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  have hmatrix : c.toMatrix v = (algebraMap ℤ ℚ).mapMatrix (b.toMatrix y) := by
    ext i j
    exact Basis.localizationLocalization_repr_algebraMap ℚ (nonZeroDivisors ℤ) K b (y j) i
  have hc : Algebra.discr ℚ c = (algebraMap ℤ ℚ) (NumberField.discr K) := by
    rw [← NumberField.discr_eq_discr K b]
    exact Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K b
  have he : Algebra.discr ℚ v =
      (((b.toMatrix y).det ^ 2 * NumberField.discr K : ℤ) : ℚ) := by
    change _ = (algebraMap ℤ ℚ) _
    rw [← c.toMatrix_map_vecMul v, Algebra.discr_of_matrix_vecMul, hc, hmatrix,
      map_mul, map_pow, RingHom.map_det]
  have hne : (b.toMatrix y).det ^ 2 * NumberField.discr K ≠ 0 := by
    intro hzero
    apply hn
    rw [he, hzero, Int.cast_zero]
  have habs : (NumberField.discr K).natAbs ≤
      ((b.toMatrix y).det ^ 2 * NumberField.discr K).natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
    rw [Int.natAbs_mul]
    exact dvd_mul_left _ _
  change _ ≤ |(Algebra.discr ℚ v : ℝ)|
  rw [he, Rat.cast_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast habs

end Q472.Arithmetic.DiscrLower
