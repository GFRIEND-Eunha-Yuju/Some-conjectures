import SheLargeSWTransfer
import SheLargeSWPrincipal
import SheLargeSWNonprincipal
open Filter
open BombieriVinogradov.SiegelWalfisz
namespace PrimeFactorOscillations.LPF
theorem major_prefix_sw : ∀ᶠ M : ℕ in Filter.atTop, ∀ {q : ℕ} [NeZero q],
    (q:ℝ) ≤ Real.log M ^ 20 → ∀ (g : ZMod q → ℂ), (∀ z, ‖g z‖ ≤ 1) →
    ∀ x : ℕ, x ≤ M → ‖(∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ZMod q)) -
      (x:ℂ)/(q.totient:ℂ)* unitFourierCoefficient g 1‖ ≤ (M:ℝ)/Real.log M^100 := by
  filter_upwards [Q404.sw_pr, Q404.sw_np,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (3:ℝ))] with M hp hn hL
  change 3 ≤ Real.log M at hL
  intro q inst hq g hg x hx
  apply sw_transfer hL hq g hg x (hp hq x hx)
  · apply hp (q := 1) _ x hx
    simpa using one_le_pow₀ (show 1 ≤ Real.log M by linarith) (n := 20)
  · exact fun χ h => hn hq χ h x hx
#print axioms major_prefix_sw
end PrimeFactorOscillations.LPF
