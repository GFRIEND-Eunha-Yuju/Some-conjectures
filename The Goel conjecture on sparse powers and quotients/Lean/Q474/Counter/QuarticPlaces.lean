import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace Q474.Counter
open Polynomial
open scoped ComplexConjugate
variable {K : Type*} [Field K]

theorem quartic_finite_modulus (v : AbsoluteValue K ℝ)
    (hv : ∀ x y, v (x + y) ≤ max (v x) (v y))
    {x : K} (hx : x ^ 4 + x + 1 = 0) : v x = 1 := by
  have h1 := hv (x ^ 4) x
  have h2 := hv x 1
  have hsum : x ^ 4 + x = -1 := eq_neg_iff_add_eq_zero.mpr hx
  have hlast : x + 1 = -(x ^ 4) := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm, ← add_assoc]
    exact hx
  rw [hsum, v.map_neg, map_one, map_pow] at h1
  rw [hlast, v.map_neg, map_pow, map_one] at h2
  rcases lt_trichotomy (v x) 1 with hlt | he | hgt
  · have hpow : v x ^ 4 < 1 := by
      simpa using pow_lt_pow_left₀ hlt (v.nonneg x) (show (4 : ℕ) ≠ 0 by decide)
    exact False.elim (not_lt_of_ge h1 (max_lt hpow hlt))
  · exact he
  · rw [max_eq_left hgt.le] at h2
    have hpow : v x < v x ^ 4 := by
      simpa using pow_lt_pow_right₀ hgt (show (1 : ℕ) < 4 by decide)
    exact False.elim (not_lt_of_ge h2 hpow)

variable [CharZero K]

theorem quartic_complex_factor (a b c d : K)
    (factor : ∀ x : K, (x - a) * (x - b) * (x - c) * (x - d) = x ^ 4 + x + 1)
    (σ : K →+* ℂ) (z : ℂ) :
    (z - σ a) * (z - σ b) * (z - σ c) * (z - σ d) = z ^ 4 + z + 1 := by
  letI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  have hp : (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      (X ^ 4 + X + 1 : K[X]) := by
    apply Polynomial.funext
    intro x
    simpa using factor x
  have hp' := congrArg (Polynomial.map σ) hp
  simpa using congrArg (Polynomial.eval z) hp'

theorem quartic_archimedean_tie (a b c d : K)
    (factor : ∀ x : K, (x - a) * (x - b) * (x - c) * (x - d) = x ^ 4 + x + 1)
    (hreal : ∀ t : ℝ, t ^ 4 + t + 1 ≠ 0)
    (σ : K →+* ℂ) {x : K} (hx : x ^ 4 + x + 1 = 0) :
    ∃ y : K, y ^ 4 + y + 1 = 0 ∧ y ≠ x ∧ ‖σ y‖ = ‖σ x‖ := by
  have hz : σ x ^ 4 + σ x + 1 = 0 := by simpa using congrArg σ hx
  have hc : conj (σ x) ^ 4 + conj (σ x) + 1 = 0 := by
    simpa using congrArg (starRingEnd ℂ) hz
  have hne : conj (σ x) ≠ σ x := by
    intro he
    have him : -(σ x).im = (σ x).im := by simpa only [Complex.conj_im] using congrArg Complex.im he
    have hi : (σ x).im = 0 := by linarith
    have hre : ((σ x).re : ℂ) = σ x := by
      apply Complex.ext
      · rfl
      · simp [hi]
    apply hreal (σ x).re
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_zero, hre] using hz
  have hprod := (quartic_complex_factor a b c d factor σ (conj (σ x))).trans hc
  simp only [mul_eq_zero, sub_eq_zero] at hprod
  obtain ⟨y, hy⟩ : ∃ y : K, conj (σ x) = σ y := by
    rcases hprod with ((ha | hb) | he) | hd
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
    · exact ⟨c, he⟩
    · exact ⟨d, hd⟩
  refine ⟨y, ?_, ?_, ?_⟩
  · apply σ.injective
    simpa only [map_add, map_one, map_zero, map_pow, ← hy] using hc
  · intro hyx
    exact hne (hy.trans (congrArg σ hyx))
  · rw [← hy, Complex.norm_conj]

end Q474.Counter
