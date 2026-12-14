import Mathlib

/-!
A monic integral equation gives an effective interval for the rational trace.
Only the coefficient maximum is needed at run time. The complex embeddings,
Cauchy bound and integrality arguments occur solely in the correctness proof.
-/

namespace Q472.Abelian.FieldRoots

open Polynomial NNReal

def coefficientMax (q : ℤ[X]) : ℕ :=
  q.support.sup fun i => (q.coeff i).natAbs

theorem le_coefficientMax (q : ℤ[X]) (i : ℕ) :
    (q.coeff i).natAbs ≤ coefficientMax q := by
  by_cases h : q.coeff i = 0
  · simp [h]
  · exact Finset.le_sup (f := fun j => (q.coeff j).natAbs) (mem_support_iff.mpr h)

private theorem int_norm (z : ℤ) : ‖(z : ℂ)‖₊ = (z.natAbs : ℝ≥0) := by
  apply NNReal.eq
  change ‖(z : ℂ)‖ = ((z.natAbs : ℝ≥0) : ℝ)
  rw [Complex.norm_intCast, NNReal.coe_natCast, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]

theorem complex_bound (q : ℤ[X]) (hm : q.Monic) (z : ℂ) (hz : aeval z q = 0) :
    ‖z‖₊ ≤ ((coefficientMax q + 1 : ℕ) : ℝ≥0) := by
  have hr : (q.map (algebraMap ℤ ℂ)).IsRoot z := by
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact hz
  have hm' := hm.map (algebraMap ℤ ℂ)
  apply (hr.norm_lt_cauchyBound hm'.ne_zero).le.trans
  rw [cauchyBound, hm'.leadingCoeff, nnnorm_one, div_one, Nat.cast_add, Nat.cast_one]
  refine add_le_add ?_ le_rfl
  apply Finset.sup_le
  intro i _
  rw [coeff_map]
  change ‖(q.coeff i : ℂ)‖₊ ≤ (coefficientMax q : ℝ≥0)
  rw [int_norm]
  exact_mod_cast le_coefficientMax q i

variable {K : Type*} [Field K] [NumberField K]

theorem trace_bound (q : ℤ[X]) (hm : q.Monic) (y : K) (hy : aeval y q = 0) :
    ∃ z : ℤ, (z : ℚ) = Algebra.trace ℚ K y ∧
      z.natAbs ≤ Module.finrank ℚ K * (coefficientMax q + 1) := by
  have hi : IsIntegral ℤ y := ⟨q, hm, hy⟩
  have ht : IsIntegral ℤ (Algebra.trace ℚ K y) := Algebra.isIntegral_trace hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  have htz : (z : ℚ) = Algebra.trace ℚ K y := by simpa using hz
  refine ⟨z, htz, ?_⟩
  have hsum : (z : ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ y := by
    rw [← trace_eq_sum_embeddings ℂ, ← htz, map_intCast]
  have hnorm : (z.natAbs : ℝ≥0) ≤
      ((Module.finrank ℚ K * (coefficientMax q + 1) : ℕ) : ℝ≥0) := by
    rw [← int_norm, hsum]
    refine (nnnorm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _σ : K →ₐ[ℚ] ℂ, ((coefficientMax q + 1 : ℕ) : ℝ≥0) := by
        apply Finset.sum_le_sum
        intro σ _
        apply complex_bound q hm
        change aeval ((σ.restrictScalars ℤ) y) q = 0
        rw [aeval_algHom_apply, hy, map_zero]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ K ℂ, nsmul_eq_mul,
          Nat.cast_mul]
  exact_mod_cast hnorm

end Q472.Abelian.FieldRoots
