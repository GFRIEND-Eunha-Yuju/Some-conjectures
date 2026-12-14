import Mathlib

/-!
Coordinate projection of polynomial vectors. The weights and the vector
entries here lie in the same field. Separation of the relevant vectors
by the chosen weights is a separate hypothesis.
-/

namespace Q472.Encoding.Weighted

open scoped BigOperators

variable {K ι : Type*} [Field K] [Fintype ι]

noncomputable def project (w : ι → K) : (ι → K) →ₗ[K] K where
  toFun v := ∑ i, v i * w i
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp [Finset.mul_sum, mul_assoc]

theorem project_apply (w v : ι → K) :
    project w v = ∑ i, v i * w i := rfl

theorem project_smul (w : ι → K) (a : K) (v : ι → K) :
    project w (a • v) = project w v * a := by
  rw [map_smul, smul_eq_mul, mul_comm]

noncomputable def poly (w : ι → K) (P : ι → Polynomial K) : Polynomial K :=
  ∑ i, P i * Polynomial.C (w i)

theorem eval_poly (w : ι → K) (P : ι → Polynomial K) (k : ℕ) :
    (poly w P).eval (k : K) = project w (fun i => (P i).eval (k : K)) := by
  change Polynomial.evalRingHom (k : K) (∑ i, P i * Polynomial.C (w i)) = _
  rw [map_sum, project_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  change (P i * Polynomial.C (w i)).eval (k : K) = (P i).eval (k : K) * w i
  rw [Polynomial.eval_mul, Polynomial.eval_C]

end Q472.Encoding.Weighted
