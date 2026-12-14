import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-! Torsion ratios among the roots of X^4 + X + 1. -/

namespace Q474.Counter

private theorem mul_star_eq_of_norm_eq {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    x * star x = y * star y := by
  change x * starRingEnd ℂ x = y * starRingEnd ℂ y
  rw [Complex.mul_conj', Complex.mul_conj', h]

/-- For roots of this quartic, the distance to -1 is the fourth power
of the distance to zero. The two distances determine a conjugate pair. -/
private theorem quartic_conj_of_norm_eq {x y : ℂ}
    (hx : x ^ 4 + x + 1 = 0) (hy : y ^ 4 + y + 1 = 0)
    (hne : x ≠ y) (h : ‖x‖ = ‖y‖) : y = star x := by
  have h₁ : ‖x + 1‖ = ‖y + 1‖ := by
    have hx₁ : x + 1 = -(x ^ 4) := by linear_combination hx
    have hy₁ : y + 1 = -(y ^ 4) := by linear_combination hy
    rw [hx₁, hy₁, norm_neg, norm_neg, norm_pow, norm_pow, h]
  have hp := mul_star_eq_of_norm_eq h
  have hp₁ := mul_star_eq_of_norm_eq h₁
  simp only [star_add, star_one] at hp₁
  have hs : x + star x = y + star y := by linear_combination hp₁ - hp
  have hz : (x - y) * (y - star x) = 0 := by linear_combination y * hs - hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))

variable {K : Type*} [Field K] {x y z : Kˣ}

theorem quartic_ratio_conj
    (hx : (x : K) ^ 4 + (x : K) + 1 = 0)
    (hy : (y : K) ^ 4 + (y : K) + 1 = 0)
    (hne : x ≠ y) (hfin : IsOfFinOrder (x / y)) (φ : K →+* ℂ) :
    φ (y : K) = star (φ (x : K)) := by
  apply quartic_conj_of_norm_eq
  · simpa only [map_add, map_pow, map_one, map_zero] using congrArg φ hx
  · simpa only [map_add, map_pow, map_one, map_zero] using congrArg φ hy
  · exact fun e => hne (Units.ext (φ.injective e))
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  rw [div_pow] at he
  have hp : x ^ n = y ^ n := div_eq_one.mp he
  have hpφ : φ (x : K) ^ n = φ (y : K) ^ n := by
    simpa only [Units.val_pow_eq_pow_val, map_pow] using
      congrArg (fun u : Kˣ => φ (u : K)) hp
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').mp
  rw [← norm_pow, ← norm_pow, hpφ]

theorem quartic_ratio_unique
    (hx : (x : K) ^ 4 + (x : K) + 1 = 0)
    (hy : (y : K) ^ 4 + (y : K) + 1 = 0)
    (hz : (z : K) ^ 4 + (z : K) + 1 = 0)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (hfinxy : IsOfFinOrder (x / y)) (hfinxz : IsOfFinOrder (x / z))
    (φ : K →+* ℂ) : y = z := by
  apply Units.ext
  apply φ.injective
  exact (quartic_ratio_conj hx hy hxy hfinxy φ).trans
    (quartic_ratio_conj hx hz hxz hfinxz φ).symm

end Q474.Counter
