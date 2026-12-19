import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.RingTheory.PowerBasis

namespace Q478.Arith

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Scale each power by the corresponding power of the denominator.
The index type stays identical to the one used by the companion matrix. -/
noncomputable def scaledPowerBasis (P : PowerBasis ℚ K) (D : ℚ) (hD : D ≠ 0) :
    Module.Basis (Fin P.dim) ℚ K :=
  P.basis.unitsSMul (fun i => Units.mk0 (D ^ i.val) (pow_ne_zero i.val hD))

@[simp] theorem scaledPowerBasis_apply (P : PowerBasis ℚ K) (D : ℚ) (hD : D ≠ 0)
    (i : Fin P.dim) : scaledPowerBasis P D hD i = (D • P.gen) ^ i.val := by
  rw [scaledPowerBasis, Module.Basis.unitsSMul_apply, P.basis_eq_pow]
  change (D ^ i.val) • (P.gen ^ i.val) = (D • P.gen) ^ i.val
  rw [Algebra.smul_def, Algebra.smul_def, map_pow, mul_pow]

end Q478.Arith
