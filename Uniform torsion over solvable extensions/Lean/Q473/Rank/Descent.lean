import Mathlib

/-! Integral obstructions to solutions of polynomial systems in varying characteristic. -/

namespace Q473.Rank

/-- An ideal which cannot vanish under a map to a characteristic-zero field
contains a nonzero natural number. No finite generation hypothesis is needed. -/
theorem exists_natCast_mem_of_no_field_map {R : Type} [CommRing R] (I : Ideal R)
    (h : ∀ (K : Type) [Field K] [CharZero K] (f : R →+* K),
      (∀ r ∈ I, f r = 0) → False) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : R) ∈ I := by
  by_contra hnone
  let S : Submonoid R :=
    { carrier := {r | ∃ n : ℕ, n ≠ 0 ∧ (n : R) = r}
      one_mem' := ⟨1, one_ne_zero, Nat.cast_one⟩
      mul_mem' := by
        rintro a b ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
        exact ⟨m * n, mul_ne_zero hm hn, Nat.cast_mul m n⟩ }
  have hIS : Disjoint (I : Set R) (S : Set R) := by
    apply Set.disjoint_left.mpr
    rintro r hr ⟨n, hn, rfl⟩
    exact hnone ⟨n, hn, hr⟩
  obtain ⟨p, hp, hIp, hpS⟩ := Ideal.exists_le_prime_disjoint I S hIS
  letI : p.IsPrime := hp
  haveI : CharZero (R ⧸ p) := by
    apply charZero_of_inj_zero
    intro n hz
    by_contra hn
    have hnp : (n : R) ∈ p := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_natCast]
      exact hz
    exact Set.disjoint_left.mp hpS hnp ⟨n, hn, rfl⟩
  apply h (FractionRing (R ⧸ p))
    ((algebraMap (R ⧸ p) (FractionRing (R ⧸ p))).comp (Ideal.Quotient.mk p))
  intro r hr
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hIp hr), map_zero]

variable {σ ι : Type}

/-- Characteristic-zero inconsistency gives an integral ideal membership certificate. -/
theorem exists_natCast_mem_span (P : ι → MvPolynomial σ ℤ)
    (h : ∀ (K : Type) [Field K] [CharZero K] (x : σ → K),
      (∀ i, MvPolynomial.aeval x (P i) = 0) → False) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range P) := by
  apply exists_natCast_mem_of_no_field_map
  intro K _ _ f hf
  let x : σ → K := fun j => f (MvPolynomial.X j)
  have heval : (MvPolynomial.aeval (R := ℤ) x).toRingHom = f := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro j
      exact MvPolynomial.aeval_X (R := ℤ) x j
  apply h K x
  intro i
  change (MvPolynomial.aeval (R := ℤ) x).toRingHom (P i) = 0
  rw [heval]
  exact hf _ (Ideal.subset_span (Set.mem_range_self i))

/-- The same integer excludes solutions over every field where its image is nonzero. -/
theorem exists_natCast_obstruction (P : ι → MvPolynomial σ ℤ)
    (h : ∀ (K : Type) [Field K] [CharZero K] (x : σ → K),
      (∀ i, MvPolynomial.aeval x (P i) = 0) → False) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ (K : Type) [Field K], (n : K) ≠ 0 →
      ∀ x : σ → K, (∀ i, MvPolynomial.aeval x (P i) = 0) → False := by
  obtain ⟨n, hn, hmem⟩ := exists_natCast_mem_span P h
  refine ⟨n, hn, ?_⟩
  intro K _ hne x hx
  have hker : Ideal.span (Set.range P) ≤
      RingHom.ker (MvPolynomial.aeval (R := ℤ) x).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (hx i)
  have hz := RingHom.mem_ker.mp (hker hmem)
  rw [map_natCast] at hz
  exact hne hz

end Q473.Rank
