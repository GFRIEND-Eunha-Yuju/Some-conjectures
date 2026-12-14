import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open Polynomial
open scoped TensorProduct

namespace Q473.CountBridge

/-- The coefficient space of monic polynomials of degree `n`. -/
def universalMonic (k : Type*) [CommRing k] (n : ℕ) : Polynomial (MvPolynomial (Fin n) k) :=
  X ^ n + ∑ i : Fin n, C (MvPolynomial.X i) * X ^ i.val

theorem universalMonic_monic (k : Type*) [CommRing k] (n : ℕ) :
    (universalMonic k n).Monic :=
  monic_X_pow_add (degree_sum_fin_lt (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) k)))

theorem universalMonic_natDegree (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) :
    (universalMonic k n).natDegree = n := by
  unfold universalMonic
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt _

theorem specialize_universalMonic {k : Type*} [CommRing k] {n : ℕ} {f : Polynomial k}
    (hf : f.Monic) (hn : f.natDegree = n) :
    (universalMonic k n).map (MvPolynomial.eval (fun i : Fin n => f.coeff i.val)) = f := by
  subst n
  simp only [universalMonic, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_X]
  have hs := f.as_sum_range_C_mul_X_pow
  rw [Finset.sum_range_succ, hf.coeff_natDegree, map_one, one_mul, add_comm,
    ← Fin.sum_univ_eq_sum_range] at hs
  exact hs.symm

/-- Vanishing of this resultant cuts out the inseparable fibres. -/
def separabilityParameter (k : Type*) [CommRing k] (n : ℕ) : MvPolynomial (Fin n) k :=
  resultant (universalMonic k n) (universalMonic k n).derivative

/-- Monicity removes the extra leading coefficient even when specialization lowers
the degree of the second polynomial. -/
theorem map_resultant_monic {R K : Type*} [CommRing R] [CommRing K] [Nontrivial K]
    (φ : R →+* K) {p : Polynomial R} (hp : p.Monic) (g : Polynomial R) :
    φ (resultant p g) = resultant (p.map φ) (g.map φ) := by
  have h : (g.map φ).natDegree ≤ g.natDegree := natDegree_map_le
  have he := resultant_add_right_deg (p.map φ) (g.map φ) (p.map φ).natDegree
    (g.map φ).natDegree (g.natDegree - (g.map φ).natDegree) le_rfl
  rw [Nat.add_sub_of_le h, (hp.map φ).coeff_natDegree, one_pow, one_mul] at he
  rw [← resultant_map_map, ← hp.natDegree_map φ]
  exact he

theorem separable_specialization_iff {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ}
    (a : Fin n → k) :
    ((universalMonic k n).map (MvPolynomial.eval a)).Separable ↔
      IsUnit (MvPolynomial.eval a (separabilityParameter k n)) := by
  rw [separabilityParameter, map_resultant_monic _ (universalMonic_monic k n),
    ← derivative_map, isUnit_resultant_iff_isCoprime ((universalMonic_monic k n).map _)]
  rfl

theorem separable_coeff_iff {k : Type*} [Field k] {n : ℕ} {f : Polynomial k}
    (hf : f.Monic) (hn : f.natDegree = n) :
    f.Separable ↔ MvPolynomial.eval (fun i : Fin n => f.coeff i.val)
        (separabilityParameter k n) ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← separable_specialization_iff, specialize_universalMonic hf hn]

/-- The root algebra of a polynomial commutes with scalar extension. -/
def rootBaseChange (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (p : Polynomial R) (q : Polynomial K) (h : p.map (algebraMap R K) = q) :
    K ⊗[R] AdjoinRoot p ≃ₐ[K] AdjoinRoot q := by
  refine (AdjoinRoot.tensorAlgEquiv (R := R) (T := K) p _ rfl).trans
    (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid R K K) _ q ?_)
  have he : ((Algebra.TensorProduct.rid R K K : K ⊗[R] R →+* K).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[R] K ⊗[R] R).toRingHom) = algebraMap R K := by
    ext r
    change Algebra.TensorProduct.rid R K K (1 ⊗ₜ[R] r) = algebraMap R K r
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
  rw [Polynomial.map_map, he, h]

/-- Specializing the universal root algebra at the coefficients of `f` yields its root algebra. -/
def rootFiberEquiv {k : Type*} [CommRing k] {n : ℕ} {f : Polynomial k}
    (hf : f.Monic) (hn : f.natDegree = n) :
    letI := (MvPolynomial.eval (fun i : Fin n => f.coeff i.val)).toAlgebra
    k ⊗[MvPolynomial (Fin n) k] AdjoinRoot (universalMonic k n) ≃ₐ[k] AdjoinRoot f := by
  letI := (MvPolynomial.eval (fun i : Fin n => f.coeff i.val)).toAlgebra
  exact rootBaseChange _ k (universalMonic k n) f (specialize_universalMonic hf hn)

end Q473.CountBridge
