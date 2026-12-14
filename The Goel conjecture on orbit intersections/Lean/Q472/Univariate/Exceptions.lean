import Mathlib

/-!
Exceptional natural indices of a nonzero polynomial amplitude.
The input certificate consists of a rational additive coordinate with
denominators cleared on the coefficients, the resulting nonzero integer
polynomial, and a list containing its nonzero coefficients. Only the list
is used to compute the search bound.
-/

namespace Q472.Univariate.Exceptions

/-- Maximum absolute value of a list of integer coefficients. -/
def bound : List ℤ → ℕ
  | [] => 0
  | c :: cs => max c.natAbs (bound cs)

theorem natAbs_le_bound {c : ℤ} {cs : List ℤ} (hc : c ∈ cs) :
    c.natAbs ≤ bound cs := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    rw [bound]
    rcases List.mem_cons.mp hc with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

variable {K : Type*} [Field K]

/-- An additive projection commutes with evaluation at natural indices. -/
theorem descend_root (p : Polynomial K) (P : Polynomial ℤ) (f : K →+ ℚ)
    (hcoeff : ∀ j, f (p.coeff j) = (P.coeff j : ℚ))
    {n : ℕ} (hn : p.eval (n : K) = 0) : P.eval (n : ℤ) = 0 := by
  have h : f (p.eval (n : K)) = ((P.eval (n : ℤ) : ℤ) : ℚ) := by
    rw [Polynomial.eval_eq_sum_range' (p := p)
          (n := p.natDegree + P.natDegree + 1) (by omega),
        Polynomial.eval_eq_sum_range' (p := P)
          (n := p.natDegree + P.natDegree + 1) (by omega),
        map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_comm, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, hcoeff,
      nsmul_eq_mul, mul_comm]
    simp only [Nat.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [hn, map_zero] at h
  exact Int.cast_eq_zero.mp h.symm

/-- After removing the maximal power of X, a positive integer root divides
the first nonzero coefficient. Zero already satisfies the bound. -/
theorem integer_root_le_trailingCoeff (P : Polynomial ℤ) (hP : P ≠ 0)
    {n : ℕ} (hn : P.eval (n : ℤ) = 0) : n ≤ P.trailingCoeff.natAbs := by
  by_cases hn0 : n = 0
  · rw [hn0]
    exact Nat.zero_le _
  have hd : (Polynomial.X : Polynomial ℤ) ^ P.natTrailingDegree ∣ P :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hi =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨q, hq⟩ := hd
  have hroot : q.IsRoot (n : ℤ) := by
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hn
    have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ hnz)
  have hconst : P.trailingCoeff = q.coeff 0 := by
    calc
      P.trailingCoeff = P.coeff P.natTrailingDegree := rfl
      _ = (Polynomial.X ^ P.natTrailingDegree * q).coeff P.natTrailingDegree :=
        congrArg (fun t : Polynomial ℤ => t.coeff P.natTrailingDegree) hq
      _ = q.coeff 0 := by
        simpa only [zero_add] using Polynomial.coeff_X_pow_mul q P.natTrailingDegree 0
  have hne : P.trailingCoeff ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP
  refine Nat.le_of_dvd (Int.natAbs_pos.mpr hne) ?_
  obtain ⟨z, hz⟩ := hroot.dvd_coeff_zero
  rw [hconst, hz, Int.natAbs_mul]
  exact dvd_mul_right n z.natAbs

theorem natRoot_le_trailingCoeff (p : Polynomial K) (P : Polynomial ℤ) (f : K →+ ℚ)
    (hcoeff : ∀ j, f (p.coeff j) = (P.coeff j : ℚ)) (hP : P ≠ 0)
    {n : ℕ} (hn : p.eval (n : K) = 0) : n ≤ P.trailingCoeff.natAbs :=
  integer_root_le_trailingCoeff P hP (descend_root p P f hcoeff hn)

/-- The executable bound permits coefficients in any order, with repetitions. -/
theorem natRoot_le_bound (p : Polynomial K) (P : Polynomial ℤ) (f : K →+ ℚ)
    (hcoeff : ∀ j, f (p.coeff j) = (P.coeff j : ℚ)) (hP : P ≠ 0)
    (coeffs : List ℤ) (hlist : ∀ j, P.coeff j ≠ 0 → P.coeff j ∈ coeffs)
    {n : ℕ} (hn : p.eval (n : K) = 0) : n ≤ bound coeffs := by
  refine le_trans (natRoot_le_trailingCoeff p P f hcoeff hP hn) ?_
  exact natAbs_le_bound (hlist P.natTrailingDegree
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP))

end Q472.Univariate.Exceptions
