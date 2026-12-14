import Mathlib

/-!
Archimedean bounds from integer annihilators. A nonzero leading integer
coefficient has norm at least one. Cauchy's bound therefore only needs
a common bound on the coefficients. The same estimate applies to an
inverse with its own annihilator.
-/

namespace Q472.Arithmetic.AlgebraicBound

open Polynomial
open scoped NNReal

theorem norm_lt (f : Polynomial ℤ) (z : ℂ) (N : ℕ)
    (hf : f ≠ 0) (hc : ∀ i, (f.coeff i).natAbs ≤ N)
    (hz : f.eval₂ (Int.castRingHom ℂ) z = 0) :
    ‖z‖ < 1 + (N : ℝ) := by
  let p := f.map (Int.castRingHom ℂ)
  have coeff_eq (i : ℕ) : p.coeff i = (f.coeff i : ℂ) := by
    simp [p, Polynomial.coeff_map]
  have coeff_norm (i : ℕ) : ‖p.coeff i‖ = ((f.coeff i).natAbs : ℝ) := by
    rw [coeff_eq, Complex.norm_intCast, ← Int.cast_natCast, Int.natCast_natAbs,
      Int.cast_abs]
  have hp : p ≠ 0 := by
    intro he
    have h : (f.leadingCoeff : ℂ) = 0 := by
      change (f.coeff f.natDegree : ℂ) = 0
      rw [← coeff_eq, he, Polynomial.coeff_zero]
    exact (Polynomial.leadingCoeff_ne_zero.mpr hf) (by exact_mod_cast h)
  have hroot : p.IsRoot z := by
    change (f.map (Int.castRingHom ℂ)).eval z = 0
    rw [Polynomial.eval_map]
    exact hz
  have hlead : 1 ≤ ‖p.leadingCoeff‖₊ := by
    have h : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
    change 0 < ‖p.coeff p.natDegree‖ at h
    rw [coeff_norm] at h
    have hn : 1 ≤ (f.coeff p.natDegree).natAbs := by
      exact Nat.succ_le_of_lt (by exact_mod_cast h)
    change (1 : ℝ) ≤ ‖p.coeff p.natDegree‖
    rw [coeff_norm]
    exact_mod_cast hn
  have hmax : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ (N : ℝ≥0) := by
    refine Finset.sup_le fun i _ => ?_
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_natCast]
    change ‖p.coeff i‖ ≤ (N : ℝ)
    rw [coeff_norm]
    exact_mod_cast hc i
  have hbound : p.cauchyBound ≤ (N : ℝ≥0) + 1 := by
    unfold Polynomial.cauchyBound
    refine add_le_add ?_ le_rfl
    apply (div_le_iff₀ (zero_lt_one.trans_le hlead)).mpr
    exact hmax.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hlead)
  have hnn := (Polynomial.IsRoot.norm_lt_cauchyBound hp hroot).trans_le hbound
  have hr := NNReal.coe_lt_coe.mpr hnn
  rw [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, add_comm (N : ℝ)] at hr
  exact hr

theorem norm_le (f : Polynomial ℤ) (z : ℂ) (d N : ℕ)
    (hf : f ≠ 0) (hd : f.natDegree ≤ d) (hc : ∀ i, (f.coeff i).natAbs ≤ N)
    (hz : f.eval₂ (Int.castRingHom ℂ) z = 0) :
    ‖z‖ ≤ 1 + ((d : ℝ) + 1) * (N : ℝ) := by
  have hd' : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  exact (norm_lt f z N hf hc hz).le.trans
    (add_le_add le_rfl (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)))

theorem norm_inv_le (f : Polynomial ℤ) (z : ℂ) (d N : ℕ)
    (hf : f ≠ 0) (hd : f.natDegree ≤ d) (hc : ∀ i, (f.coeff i).natAbs ≤ N)
    (hz : f.eval₂ (Int.castRingHom ℂ) z⁻¹ = 0) :
    ‖z⁻¹‖ ≤ 1 + ((d : ℝ) + 1) * (N : ℝ) :=
  norm_le f z⁻¹ d N hf hd hc hz

end Q472.Arithmetic.AlgebraicBound
