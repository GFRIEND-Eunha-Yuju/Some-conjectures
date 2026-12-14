import Q472.Univariate.ReaderSearch
import Q472.Univariate.Residual
import Q472.Spectrum.Polynomial

/-!
The polynomial orbit with base one admits a rational parametrization
in the binomial basis. The coordinate polynomials witness that this
parametrization is polynomial. Evaluation and parameter recovery use
only rational arithmetic on the vectors of the original chain.
-/

namespace Q472.Univariate.Binomial

variable {r D : ℕ} (v : Fin (D + 1) → Fin r → ℚ)

def eval (t : ℚ) (j : Fin r) : ℚ :=
  ∑ k : Fin (D + 1),
    (∏ i ∈ Finset.range k.val, (t - (i : ℚ))) / (k.val.factorial : ℚ) * v k j

theorem read_eval (hD : 1 ≤ D) (hlin : LinearIndependent ℚ v) (t : ℚ) :
    Residual.read (ReaderSearch.search v ⟨1, Nat.lt_succ_of_le hD⟩ hlin) (eval v t) = t := by
  calc
    _ = ∑ k : Fin (D + 1),
        (∏ i ∈ Finset.range k.val, (t - (i : ℚ))) / (k.val.factorial : ℚ) *
          (∑ j, ReaderSearch.search v ⟨1, Nat.lt_succ_of_le hD⟩ hlin j * v k j) := by
      simp only [Residual.read, eval, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      exact mul_left_comm _ _ _
    _ = t := by
      rw [Finset.sum_eq_single_of_mem (⟨1, Nat.lt_succ_of_le hD⟩ : Fin (D + 1))
        (Finset.mem_univ _)]
      · simp [ReaderSearch.search_correct]
      · intro k _ hk
        simp [ReaderSearch.search_correct, hk]

noncomputable def poly (j : Fin r) : Polynomial ℚ :=
  ∑ k : Fin (D + 1),
    Q472.Spectrum.PolynomialOrbit.weight (1 : ℚ) k.val * Polynomial.C (v k j)

open Polynomial in
private theorem weight_eval (k : ℕ) (t : ℚ) :
    (Q472.Spectrum.PolynomialOrbit.weight (1 : ℚ) k).eval t =
      (∏ i ∈ Finset.range k, (t - (i : ℚ))) / (k.factorial : ℚ) := by
  simp only [Q472.Spectrum.PolynomialOrbit.weight, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_prod_range, one_pow, inv_one, mul_one, div_eq_mul_inv]
  exact mul_comm _ _

theorem eval_eq (t : ℚ) : eval v t = Residual.eval (poly v) t := by
  funext j
  simp only [eval, Residual.eval, poly, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, weight_eval]

theorem eval_nat (n : ℕ) :
    eval v n = ∑ i : Fin (D + 1), (n.choose i.val : ℚ) • v i := by
  rw [eval_eq]
  funext j
  rw [Finset.sum_apply]
  simp only [Residual.eval, poly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Q472.Spectrum.PolynomialOrbit.eval_weight, one_pow, inv_one,
    mul_one, Pi.smul_apply, smul_eq_mul]

end Q472.Univariate.Binomial
