import Q472.Spectral
import Q472.Arithmetic.Compare

/-!
# Reading a number-field power sum from a vector meeting

Projection to one root is made before estimating heights. The ambient
complex vector space need not admit an additive embedding in a number field.
-/

namespace Q472.Arithmetic.Readout

open Q472.Spectral

variable {K I J V : Type*} [Field K] [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V]

def roots (σ : K →+* ℂ) (a : I → Kˣ) (i : I) : ℂ := σ (a i : K)

omit [Fintype I] in
theorem roots_ne_zero (σ : K →+* ℂ) (a : I → Kˣ) (i : I) : roots σ a i ≠ 0 :=
  fun he => Units.ne_zero (a i) (σ.injective (he.trans (map_zero σ).symm))

theorem eval_map (σ : K →+* ℂ) (p : Polynomial K) (k : ℕ) :
    (p.map σ).eval (k : ℂ) = σ (p.eval (k : K)) := by
  rw [← map_natCast σ k, Polynomial.eval_map_apply]

theorem power_eq (σ : K →+* ℂ) (a : I → Kˣ) (b : J → Kˣ)
    (x : I → ℕ → V) (y : J → ℕ → V) {n m : ℕ} (i : I)
    (L : V →ₗ[ℂ] ℂ) (p : J → Polynomial K)
    (hself : L (x i n) = 1) (hother : ∀ k, k ≠ i → L (x k n) = 0)
    (hp : ∀ j, L (y j m) = σ ((p j).eval (m : K)))
    (e : (∑ k, term (roots σ a) x n k) = ∑ j, term (roots σ b) y m j) :
    (a i : K) ^ n = ∑ j, (p j).eval (m : K) * (b j : K) ^ m := by
  classical
  apply σ.injective
  rw [map_pow, map_sum]
  calc
    _ = L (∑ k, term (roots σ a) x n k) := by
      rw [map_sum, Finset.sum_eq_single i]
      · rw [term, map_smul, hself, smul_eq_mul, mul_one, roots]
      · intro k _ hk
        rw [term, map_smul, hother k hk, smul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    _ = L (∑ j, term (roots σ b) y m j) := congrArg L e
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [term, map_smul, hp j, smul_eq_mul, roots, map_mul, map_pow, mul_comm]

/- The individual reader identities also supply the injectivity needed
to retain the occurrence indices of the matching. -/
omit [Fintype I] in
theorem term_injective (σ : K →+* ℂ) (a : I → Kˣ) (x : I → ℕ → V)
    (L : I → V →ₗ[ℂ] ℂ) (n : ℕ)
    (hself : ∀ i, L i (x i n) = 1)
    (hother : ∀ i k, k ≠ i → L i (x k n) = 0) :
    Function.Injective (term (roots σ a) x n) := by
  intro i k h
  by_contra hne
  have he := congrArg (L i) h
  rw [term, term, map_smul, map_smul, hself i, hother i k (Ne.symm hne),
    smul_zero, smul_eq_mul, mul_one] at he
  exact pow_ne_zero n (roots_ne_zero σ a i) he

end Q472.Arithmetic.Readout
