import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The quartic example in §7. Integral monic factors suffice by Gauss's lemma. -/

namespace Q474.Counter

open Polynomial

theorem quartic_real_pos (x : ℝ) : 0 < x ^ 4 + x + 1 := by
  nlinarith [sq_nonneg (2 * x ^ 2 - 1), sq_nonneg (2 * x + 1)]

theorem quartic_real_ne_zero (x : ℝ) : x ^ 4 + x + 1 ≠ 0 :=
  (quartic_real_pos x).ne'

theorem quartic_constant {R : Type*} [CommRing R] :
    (X ^ 4 + X + 1 : R[X]).coeff 0 = 1 := by
  simp [coeff_X_pow]

theorem quartic_natDegree {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 4 + X + 1 : R[X]).natDegree = 4 := by
  have h : (X ^ 4 + X : R[X]).natDegree = 4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    norm_num
  rw [natDegree_add_eq_left_of_natDegree_lt, h]
  rw [h, natDegree_one]
  decide

theorem quartic_monic {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 4 + X + 1 : R[X]).Monic := by
  rw [Monic, leadingCoeff, quartic_natDegree]
  norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]

/-- A linear factor would have constant term ±1 and take an even value at 1.
Two quadratic factors have equal constant terms, so their product's linear
coefficient is that common constant times the cubic coefficient. -/
theorem quartic_irreducible_int : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  apply (quartic_monic (R := ℤ)).irreducible_iff_natDegree'.mpr
  constructor
  · intro h
    have hd := quartic_natDegree (R := ℤ)
    rw [h, natDegree_one] at hd
    omega
  intro f g hf hg hfg hdeg
  rw [Finset.mem_Ioc, quartic_natDegree] at hdeg
  have h0 : f.coeff 0 * g.coeff 0 = 1 := by
    rw [← mul_coeff_zero, hfg, quartic_constant]
  have hcases : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hcases with hg1 | hg2
  · have he := congrArg (fun p : ℤ[X] => p.eval 1) hfg
    rw [hg.eq_X_add_C hg1] at he
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h0 with ⟨_, h⟩ | ⟨_, h⟩ <;>
      norm_num [eval_mul, eval_add, eval_pow, h] at he <;> omega
  · have hsum := hf.natDegree_mul hg
    rw [hfg, quartic_natDegree, hg2] at hsum
    have hf2 : f.natDegree = 2 := by omega
    have h3 := hf.nextCoeff_mul hg
    rw [hfg] at h3
    simp only [nextCoeff, quartic_natDegree, hf2, hg2] at h3
    have hs : f.coeff 1 + g.coeff 1 = 0 := by
      simpa [coeff_add, coeff_X_pow, coeff_X, coeff_one] using h3.symm
    have h1 : f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 = 1 := by
      rw [← mul_coeff_one, hfg]
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    rw [Int.eq_of_mul_eq_one h0, mul_comm (g.coeff 0) (g.coeff 1),
      ← add_mul, add_comm (g.coeff 1), hs, zero_mul] at h1
    exact zero_ne_one h1

theorem quartic_irreducible : Irreducible (X ^ 4 + X + 1 : ℚ[X]) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (quartic_monic (R := ℤ)).isPrimitive).mp quartic_irreducible_int
  simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one] using h

end Q474.Counter
