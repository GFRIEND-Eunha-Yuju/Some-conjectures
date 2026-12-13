import SheLargeSW
import PrimeFactorOscillations.Helpers.HamiltonianPrimeMajorArc
open Filter
namespace PrimeFactorOscillations.LPF

theorem major_prefix_eventually_of_sw
    (hSW : ∀ᶠ M : ℕ in Filter.atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Real.log M ^ 20 →
      ∀ (g : ZMod q → ℂ), (∀ z, ‖g z‖ ≤ 1) → ∀ x : ℕ, x ≤ M →
        ‖(∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ZMod q)) -
          (x:ℂ)/(q.totient:ℂ)* unitFourierCoefficient g 1‖ ≤ (M:ℝ)/Real.log M^100) :
    ∀ᶠ M : ℕ in Filter.atTop, MajorPrefix M (Nat.floor (Real.log M ^ 20)) := by
  filter_upwards [hSW, (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 1)] with M hM hl
  change 1 ≤ Real.log M at hl
  intro q inst hq g hg x hx
  have hfl : (↑(Nat.floor (Real.log M ^ 20)):ℝ) ≤ Real.log M ^ 20 := Nat.floor_le (by positivity)
  refine (hM (le_trans (by exact_mod_cast hq : (q:ℝ) ≤ ↑(Nat.floor (Real.log M ^ 20))) hfl) g hg x hx).trans ?_
  have hp : 0 < Nat.floor (Real.log M ^ 20) := lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne q)) hq
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    _ ≤ (Real.log M ^ 20)^4 := by gcongr
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hl (by decide)
end PrimeFactorOscillations.LPF

namespace PrimeFactorOscillations.LPF
theorem major_prefix_eventually :
    ∀ᶠ M : ℕ in Filter.atTop, MajorPrefix M (Nat.floor (Real.log M ^ 20)) :=
  major_prefix_eventually_of_sw major_prefix_sw

#print axioms major_prefix_eventually
end PrimeFactorOscillations.LPF
