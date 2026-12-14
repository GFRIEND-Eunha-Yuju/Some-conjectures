import Mathlib

namespace Q475

/-- Rational independence of logarithms together with the period rules out
    nontrivial multiplicative relations even modulo roots of unity. -/
theorem generator_exp_independent {r : ℕ} (β : Fin r → ℂ)
    (hβ : LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))
    (u : Fin r → ℤ) (d : ℕ) (hd : 0 < d)
    (hu : (∏ j, (Complex.exp (β j)) ^ (u j)) ^ d = 1) :
    ∀ j, u j = 0 := by
  have hexp : Complex.exp ((d : ℂ) * ∑ j, (u j : ℂ) * β j) = 1 := by
    simpa only [Complex.exp_nat_mul, Complex.exp_sum, Complex.exp_int_mul] using hu
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  let c : Fin (r + 1) → ℚ :=
    Fin.cons ((-k : ℤ) : ℚ) (fun j : Fin r => (((d : ℤ) * u j : ℤ) : ℚ))
  have hrel : ∑ i, c i • (Fin.cons (2 * Real.pi * Complex.I : ℂ) β :
      Fin (r + 1) → ℂ) i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ, Rat.smul_def, Rat.cast_intCast]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, neg_mul, mul_assoc]
    rw [← Finset.mul_sum, hk]
    ring
  intro j
  have hj := Fintype.linearIndependent_iff.mp hβ c hrel j.succ
  simp only [c, Fin.cons_succ] at hj
  have hprod : (d : ℤ) * u j = 0 := by exact_mod_cast hj
  exact (mul_eq_zero.mp hprod).resolve_left (by exact_mod_cast hd.ne')

end Q475
