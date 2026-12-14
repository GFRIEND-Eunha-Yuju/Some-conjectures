import Mathlib
import Q476.GrowthDet
import Q476.GrowthIdeal
import Q476.GrowthIdealBasis
import Q476.GrowthIntegral

namespace Q476.Growth

open NumberField

/-- The machine input is the integral change-of-basis matrix. -/
def normFromMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : ℕ :=
  (integerDet A).natAbs

variable {K J : Type*} [Field K] [NumberField K] {r : ℕ}

def IdealMatrix (y : J → 𝓞 K) (A : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (bI : Module.Basis (Fin r) ℤ ↥(Ideal.span (Set.range y))),
    A = b.toMatrix (fun i => (bI i : 𝓞 K))

theorem normFromMatrix_eq {A : Matrix (Fin r) (Fin r) ℤ} {y : J → 𝓞 K}
    (valid : IdealMatrix y A) :
    normFromMatrix A = (Ideal.span (Set.range y)).absNorm := by
  obtain ⟨b, bI, rfl⟩ := valid
  rw [normFromMatrix, integerDet_eq]
  exact (ideal_absNorm_eq_matrix_det b (Ideal.span (Set.range y)) bI).symm

/-- Every nonzero tuple has an integral representative with such a matrix.
    The matrix can use any pair of certified integral bases. -/
theorem exists_ideal_matrix [Finite J] (x : J → K) (hx : x ≠ 0) :
    ∃ (y : J → 𝓞 K) (c : K)
      (A : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ),
      y ≠ 0 ∧ c ≠ 0 ∧ (fun j => (y j : K)) = c • x ∧ IdealMatrix y A := by
  obtain ⟨y, hy, c, hc, scale⟩ := integral_coordinates x hx
  exact ⟨y, c, (integer_basis K).toMatrix (fun i => (coordinate_ideal_basis hy i : 𝓞 K)),
    hy, hc, scale, integer_basis K, coordinate_ideal_basis hy, rfl⟩

end Q476.Growth
