import Mathlib
import BombieriVinogradov.Assembly.WeightedBombieriVinogradov.SmallConductors.Maximal
import BombieriVinogradov.Helpers.RealAnalysis.SqrtLogAbsorption

open Filter BombieriVinogradov
namespace Q404

/-- Uniform cancellation up to every endpoint below the common cutoff. -/
theorem sw_np : ∀ᶠ M : ℕ in Filter.atTop, ∀ {q : ℕ} [NeZero q],
    (q : ℝ) ≤ Real.log M ^ 20 → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℕ, x ≤ M →
    ‖SiegelWalfisz.characterChebyshevSum x χ‖ ≤ (M : ℝ) / Real.log M ^ 121 := by
  obtain ⟨a, ha, sw⟩ := WeightedBombieriVinogradov.maximal_siegel_walfisz
  obtain ⟨C, hC, hsw⟩ := sw (20 : ℕ) (by norm_num)
  have hdec := RealAnalysis.eventually_log_rpow_mul_exp_sqrt_le_one (122 : ℕ) ha
  have htop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually hdec, htop.eventually (eventually_ge_atTop (Real.exp 4)),
    (Real.tendsto_log_atTop.comp htop).eventually (eventually_ge_atTop C)] with M hd hM hlog
  change C ≤ Real.log M at hlog
  have hL := hC.trans_le hlog
  rw [Real.rpow_natCast] at hd
  intro q _ hq χ hχ x hx
  have hb := hsw χ hχ hM (by rw [Real.rpow_natCast]; exact hq)
  have hx' : x ∈ Finset.range (⌊(M : ℝ)⌋₊ + 1) := by simpa using hx
  refine le_trans (b := VaughanMeanValue.maximalPsiNorm M χ) ?_ (hb.trans ?_)
  · exact Finset.le_sup' (fun y => ‖VaughanMeanValue.psiCharacterSum y q χ‖) hx'
  apply le_trans (mul_le_mul_of_nonneg_right hlog (by positivity))
  apply (le_div_iff₀ (by positivity : 0 < Real.log M ^ 121)).mpr
  calc
    _ = (M : ℝ) * (Real.log M ^ 122 * Real.exp (-(a * Real.sqrt (Real.log M)))) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hd

end Q404
