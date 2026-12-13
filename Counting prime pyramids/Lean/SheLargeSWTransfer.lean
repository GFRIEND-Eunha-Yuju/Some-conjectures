/-
Copyright (c) 2026 Prime Factor Oscillations contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prime Factor Oscillations contributors
-/
import PrimeFactorOscillations.Helpers.LPFCharacterFourier
import Mathlib
import BombieriVinogradov.Assembly.SiegelWalfisz.Main

open scoped Classical
namespace PrimeFactorOscillations.LPF
open Filter
open BombieriVinogradov.SiegelWalfisz

theorem norm_primePrefix_nonunit_phase_le {N x : Nat} [NeZero N] {E : ℝ}
    (hp : ‖characterChebyshevSum x (1 : DirichletCharacter ℂ N) - (x:ℂ)‖ ≤ E)
    (hp1 : ‖characterChebyshevSum x (1 : DirichletCharacter ℂ 1) - (x:ℂ)‖ ≤ E)
    (g : ZMod N -> Complex) (hg : forall z, norm (g z) <= 1) :
    norm (Finset.sum ((Finset.Icc 1 x).filter (fun n : Nat => Not (IsUnit (n : ZMod N))))
      (fun n => (ArithmeticFunction.vonMangoldt n : Complex) * g (n : ZMod N))) <=
        2 * E := by
  classical
  let S : Finset Nat := Finset.Icc 1 x
  let V : Finset Nat := S.filter (fun n => Not (IsUnit (n : ZMod N)))
  have hPrincipal (z : ZMod N) :
      (1 : DirichletCharacter Complex N) z = if IsUnit z then 1 else 0 := by
    by_cases h : IsUnit z
    . rw [ite_eq_left h]
      exact MulChar.one_apply_coe h.unit
    . rw [ite_eq_right h]
      exact MulChar.map_nonunit _ h
  have hPrimitive : characterChebyshevSum x (1 : DirichletCharacter Complex 1) =
      Finset.sum S (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    have hOne (n : Nat) : (1 : DirichletCharacter Complex 1) (n : ZMod 1) = 1 := by
      rw [show (n : ZMod 1) = 1 from Subsingleton.elim _ _]
      exact map_one _
    simp only [characterChebyshevSum, BombieriVinogradov.VaughanMeanValue.psiCharacterSum,
      hOne, mul_one, S]
  have hDifference : characterChebyshevSum x (1 : DirichletCharacter Complex N) -
      Finset.sum S (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) =
      -Finset.sum V (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    change Finset.sum S (fun n => (ArithmeticFunction.vonMangoldt n : Complex) *
      (1 : DirichletCharacter Complex N) (n : ZMod N)) -
      Finset.sum S (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) = _
    rw [<- Finset.sum_sub_distrib]
    simp only [V, Finset.sum_filter, <- Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : IsUnit (n : ZMod N)
    . simp [hPrincipal, h]
    . simp [hPrincipal, h]
  have hCorrection := norm_sub_le_norm_sub_add_norm_sub (characterChebyshevSum x (1 : DirichletCharacter ℂ N)) (x:ℂ) (characterChebyshevSum x (1 : DirichletCharacter ℂ 1))
  rw [norm_sub_rev (x:ℂ) _] at hCorrection
  have hu := hCorrection.trans (add_le_add hp hp1)
  rw [hPrimitive, hDifference, norm_neg, ← two_mul] at hu
  have hCast : ((Finset.sum V (fun n => ArithmeticFunction.vonMangoldt n) : Real) : Complex) =
      Finset.sum V (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) := by simp
  have hNonneg : 0 <= Finset.sum V (fun n => ArithmeticFunction.vonMangoldt n) :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  rw [<- hCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNonneg] at hu
  change norm (Finset.sum V (fun n => (ArithmeticFunction.vonMangoldt n : Complex) *
    g (n : ZMod N))) <= _
  calc
    _ <= Finset.sum V (fun n => norm ((ArithmeticFunction.vonMangoldt n : Complex) *
        g (n : ZMod N))) := norm_sum_le _ _
    _ <= Finset.sum V (fun n => ArithmeticFunction.vonMangoldt n) := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg (n : ZMod N))
        ArithmeticFunction.vonMangoldt_nonneg
    _ <= _ := hu

theorem primePrefix_phase_sum_split {N x : Nat} [NeZero N]
    (g : ZMod N -> Complex) :
    Finset.sum (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex) *
      g (n : ZMod N)) =
      weightedUnitSum (Finset.Icc 1 x) (fun n : Nat => (n : ZMod N))
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) g +
      Finset.sum ((Finset.Icc 1 x).filter (fun n : Nat => Not (IsUnit (n : ZMod N))))
        (fun n => (ArithmeticFunction.vonMangoldt n : Complex) * g (n : ZMod N)) := by
  classical
  simp only [weightedUnitSum, Finset.sum_filter, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : IsUnit (n : ZMod N) <;> simp [h]

theorem sw_transfer {M : ℕ} (hL : 3 ≤ Real.log M)
    {q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ Real.log M ^ 20) (g : ZMod q → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ 1) (x : ℕ)
    (hPr : ‖characterChebyshevSum x (1 : DirichletCharacter ℂ q) - (x:ℂ)‖ ≤ (M:ℝ)/Real.log M^121)
    (hPr1 : ‖characterChebyshevSum x (1 : DirichletCharacter ℂ 1) - (x:ℂ)‖ ≤ (M:ℝ)/Real.log M^121)
    (hNp : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖characterChebyshevSum x χ‖ ≤ (M:ℝ)/Real.log M^121) :
    ‖(∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ZMod q)) -
      (x:ℂ)/(q.totient:ℂ)* unitFourierCoefficient g 1‖ ≤ (M:ℝ)/Real.log M^100 := by
  have hl : 0 < Real.log M := by linarith
  have hU := norm_weightedUnitSum_sub_center_le (Finset.Icc 1 x)
    (fun n : ℕ => (n : ZMod q)) (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
    g (x:ℂ) ((M:ℝ)/Real.log M^121) (by positivity) (fun a => hg a) (by
      intro χ
      change ‖characterChebyshevSum x χ - _‖ ≤ _
      by_cases h : χ = 1
      · simpa [h] using hPr
      · simpa [h] using hNp χ h)
  have hV := norm_primePrefix_nonunit_phase_le hPr hPr1 g hg
  rw [primePrefix_phase_sum_split, add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hU hV).trans ?_)
  have h1 := one_le_pow₀ (show 1 ≤ Real.log M by linarith) (n := 20)
  have hsq : Real.sqrt q.totient ≤ Real.log M^20 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, le_trans (Nat.cast_le.mpr (Nat.totient_le q)) (hq.trans (by nlinarith))⟩
  rw [← add_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : Real.sqrt q.totient + 2 ≤ Real.log M ^ 21 := by
    rw [pow_succ]
    nlinarith
  convert mul_le_mul_of_nonneg_right hb (show 0 ≤ M * Real.log M ^ 100 by positivity) using 1 <;> ring
end PrimeFactorOscillations.LPF
