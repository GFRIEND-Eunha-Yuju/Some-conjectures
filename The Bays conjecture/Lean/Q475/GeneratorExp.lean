import Mathlib

open Filter

namespace Q475

theorem generator_exp {n r : ℕ} (β : Fin r → ℂ) (N : ℕ)
    (x : Fin n → ℂ) (M : Fin n → Fin r → ℤ) (k : Fin n → ℤ)
    (hx : ∀ i, (N : ℂ) * x i = (∑ j, (M i j : ℂ) * β j) +
      (k i : ℂ) * (2 * Real.pi * Complex.I)) (i : Fin n) :
    Complex.exp ((N : ℂ) * x i) = ∏ j, Complex.exp (β j) ^ M i j := by
  have hp : Complex.exp ((k i : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨k i, by ring⟩
  rw [hx, Complex.exp_add, hp, mul_one, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ => Complex.exp_int_mul _ _

theorem generator_exp_div_pow (β : ℂ) (N : ℕ) (hN : 0 < N) :
    Complex.exp (β / (N : ℂ)) ^ N = Complex.exp β := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn]

theorem generator_exp_div_algebraic (β : ℂ) (N : ℕ) (hN : 0 < N)
    (ha : IsAlgebraic ℚ (Complex.exp β)) :
    IsAlgebraic ℚ (Complex.exp (β / (N : ℂ))) := by
  apply IsAlgebraic.of_pow hN
  rwa [generator_exp_div_pow β N hN]

theorem generator_prod_div_pow {r : ℕ} (β : Fin r → ℂ)
    (N : ℕ) (hN : 0 < N) (u : Fin r → ℤ) :
    (∏ j, Complex.exp (β j / (N : ℂ)) ^ u j) ^ N =
      ∏ j, Complex.exp (β j) ^ u j := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul,
    mul_left_comm (N : ℂ), mul_div_cancel₀ _ hn]

/-- All points in one ultrafilter class use the same tuple of torsion factors. -/
theorem generator_untwist {ι : Type*} {n r : ℕ} (𝓤 : Ultrafilter ι)
    (β : Fin r → ℂ) (N : ℕ) (hN : 0 < N)
    (x : ι → Fin n → ℂ) (M : ι → Fin n → Fin r → ℤ) (k : ι → Fin n → ℤ)
    (hx : ∀ a i, (N : ℂ) * x a i = (∑ j, (M a i j : ℂ) * β j) +
      (k a i : ℂ) * (2 * Real.pi * Complex.I)) :
    ∃ ζ : Fin n → ℂ, (∀ i, ζ i ^ N = 1) ∧
      ∀ᶠ a in (𝓤 : Filter ι), ∀ i, Complex.exp (x a i) =
        ζ i * ∏ j, Complex.exp (β j / (N : ℂ)) ^ M a i j := by
  classical
  let p (a : ι) (i : Fin n) := ∏ j, Complex.exp (β j / (N : ℂ)) ^ M a i j
  have hp (a : ι) (i : Fin n) : p a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (Complex.exp_ne_zero _)
  have hpow (a : ι) (i : Fin n) : (Complex.exp (x a i) / p a i) ^ N = 1 := by
    rw [div_pow, ← Complex.exp_nat_mul, generator_exp β N (x a) (M a) (k a) (hx a) i]
    have he : p a i ^ N = ∏ j, Complex.exp (β j) ^ M a i j :=
      generator_prod_div_pow β N hN (M a i)
    rw [← he, div_self (pow_ne_zero _ (hp a i))]
  let roots := Polynomial.nthRootsFinset N (1 : ℂ)
  have hev : ∀ᶠ a in (𝓤 : Filter ι), ∃ ζ : Fin n → ↥roots,
      ∀ i, Complex.exp (x a i) = (ζ i : ℂ) * p a i := by
    filter_upwards with a
    refine ⟨fun i => ⟨Complex.exp (x a i) / p a i,
      (Polynomial.mem_nthRootsFinset hN (1 : ℂ)).mpr (hpow a i)⟩, ?_⟩
    intro i
    exact (div_mul_cancel₀ _ (hp a i)).symm
  obtain ⟨ζ, hζ⟩ := Ultrafilter.eventually_exists_iff.mp hev
  exact ⟨fun i => (ζ i : ℂ), fun i =>
    (Polynomial.mem_nthRootsFinset hN (1 : ℂ)).mp (ζ i).property, hζ⟩

end Q475
