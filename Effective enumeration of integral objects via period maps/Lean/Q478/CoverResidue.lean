import Mathlib

namespace Q478.Cover

universe u

private theorem intJacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    apply bot_unique
    intro x hx
    have hu := Int.isUnit_iff_abs_eq.mp (Ideal.mem_jacobson_bot.mp hx 3)
    rw [Ideal.mem_bot]
    rcases le_total 0 (x * 3 + 1) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hu
      omega
    · rw [abs_of_nonpos hneg] at hu
      omega
  · letI := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finiteIntField (K : Type u) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  letI := intJacobson
  letI := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hn : ¬ Function.Injective (algebraMap ℤ K) := by
    intro hi
    have hf : IsField ℤ := isField_of_isIntegral_of_isField hi (Field.toIsField K)
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel (show (2 : ℤ) ≠ 0 by decide)
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a, b, hab, hne⟩ := hn
  apply Module.finite_of_fg_torsion K
  intro x
  refine ⟨⟨a - b, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)⟩, ?_⟩
  change (a - b) • x = 0
  rw [Algebra.smul_def, map_sub, hab, sub_self, zero_mul]

/-- A maximal quotient of a nonzero finite-type integer algebra gives a finite field. -/
theorem exists_finite_residue (R : Type u) [CommRing R] [Nontrivial R]
    [Algebra.FiniteType ℤ R] :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K), Nonempty (R →+* K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  letI := Ideal.Quotient.field m
  have hft : Algebra.FiniteType ℤ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mk m).toIntAlgHom
      Ideal.Quotient.mk_surjective
  exact ⟨R ⧸ m, Ideal.Quotient.field m,
    @finiteIntField (R ⧸ m) (Ideal.Quotient.field m) hft, ⟨Ideal.Quotient.mk m⟩⟩

end Q478.Cover
