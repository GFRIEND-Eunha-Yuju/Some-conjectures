import Q474.Arithmetic.EffectiveTrial
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.GaussNorm

/-! A monic cofactor controls the denominator and the conjugates of
every coefficient of the other factor. No hypothesis on the leading
coefficient of the input polynomial is necessary. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Arith
open Polynomial
variable {K : Type*} [Field K] [NumberField K] {p g h : K[X]}

theorem factor_integral (he : p = g * h) (hm : h.Monic)
    {D : ℕ} (hd : ∀ i, IsIntegral ℤ ((D : K) * p.coeff i)) (n : ℕ) :
    IsIntegral ℤ ((D : K) * g.coeff n) := by
  apply (FinPlace.isIntegral_iff _).mpr
  intro v
  have hl : 1 ≤ h.gaussNorm v.abv 1 := by
    have hh : h.coeff h.natDegree = 1 := hm
    simpa only [hh,map_one,one_pow,mul_one] using
      h.le_gaussNorm v.abv (show (0 : ℝ) ≤ 1 from zero_le_one) h.natDegree
  have hg : v.abv (g.coeff n) ≤ g.gaussNorm v.abv 1 := by
    simpa only [one_pow,mul_one] using
      g.le_gaussNorm v.abv (show (0 : ℝ) ≤ 1 from zero_le_one) n
  have hle : v.abv (g.coeff n) ≤ p.gaussNorm v.abv 1 := by
    rw [he,gaussNorm_mul v.isNonarchimedean zero_lt_one]
    exact hg.trans (le_mul_of_one_le_right ((v.abv.nonneg _).trans hg) hl)
  obtain ⟨i,hi⟩ := p.exists_eq_gaussNorm v.abv 1
  rw [hi, one_pow,mul_one] at hle
  have hs := (FinPlace.isIntegral_iff _).mp (hd i) v
  rw [map_mul] at hs ⊢
  exact (mul_le_mul_of_nonneg_left hle (v.abv.nonneg _)).trans hs

theorem factor_arch_bound (hp : p ≠ 0) (he : p = g * h) (hm : h.Monic)
    {Y : ℕ} (hy : ∀ i, ∀ σ : K →+* ℂ, ‖σ (p.coeff i)‖ ≤ (Y : ℝ))
    (n : ℕ) (σ : K →+* ℂ) :
    ‖σ (g.coeff n)‖ ≤ ((2 ^ p.natDegree * ((p.natDegree + 1) * Y) : ℕ) : ℝ) := by
  have hh : 1 ≤ (h.map σ).mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [(hm.map σ).leadingCoeff,norm_one])
  have hc := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure n (g.map σ) (h.map σ) hh
  rw [coeff_map,natDegree_map,← Polynomial.map_mul,← he] at hc
  have hd : g.natDegree ≤ p.natDegree := natDegree_le_of_dvd ⟨h,he⟩ hp
  have hb : g.natDegree.choose n ≤ 2 ^ p.natDegree := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
    apply Nat.choose_le_two_pow
  have hs : (p.map σ).mahlerMeasure ≤ (((p.natDegree + 1) * Y : ℕ) : ℝ) := by
    apply (mahlerMeasure_le_sum_norm_coeff _).trans
    rw [Polynomial.sum_def]
    have hsub : (p.map σ).support ⊆ Finset.range (p.natDegree + 1) := by
      intro i hi
      rw [Finset.mem_range, Nat.lt_succ_iff, ← natDegree_map (p := p) σ]
      exact le_natDegree_of_ne_zero (mem_support_iff.mp hi)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    calc
      _ ≤ ∑ _i ∈ (p.map σ).support, (Y : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [coeff_map]
        exact hy i σ
      _ = (((p.map σ).support.card * Y : ℕ) : ℝ) := by simp
      _ ≤ _ := Nat.cast_le.mpr (Nat.mul_le_mul_right Y hcard)
  rw [Nat.cast_mul]
  exact hc.trans (mul_le_mul (Nat.cast_le.mpr hb) hs (mahlerMeasure_nonneg _) (Nat.cast_nonneg _))

end Q474.Arithmetic
