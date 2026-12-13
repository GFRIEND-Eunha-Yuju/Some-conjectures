import OtterRenew
import OtterMixture
import OtterTails
import OtterStirling
import OtterDiagonal
import OtterDissymmetry
open Filter Topology PowerSeries Finset
namespace Walsh.Otter

theorem limit_mixture (r u : ℕ → ℝ) (ρ : ℝ) (hr : ∀ n, 0 ≤ r n)
    (hρ : 0 < ρ) (h1 : ρ < 1) (hs : HasSum (fun n => r n * ρ^n) 1)
    (hd : ∀ n : ℕ, 2*u n = 2*r n + (if Even n then r (n/2) else 0) -
      ∑ k ∈ range (n+1), r k * r (n-k))
    (P : PowerSeries ℝ) (hP : ∀ n, 0 ≤ coeff n P) (h0 : coeff 0 P = 0)
    (hps : HasSum (fun n => coeff n P) 1)
    (μ : ℝ) (hm : 1 ≤ μ) (hm' : μ < 2) (hpm : HasSum (fun n : ℕ => (n:ℝ)*coeff n P) μ)
    (hx : ∃ x > (1:ℝ), Summable (fun n => coeff n P*x^n))
    (c : ℕ → ℝ)
    (hc : ∀ k : ℕ, c k = if k = 0 then 0 else (k : ℝ)^(k-1) * Real.exp (-(k:ℝ)) / k.factorial)
    (hcr : ∀ n : ℕ, r n * ρ^n = ∑ k ∈ range (n+1), c k * coeff n (P^k))
    (hcu : ∀ n : ℕ, let R := PowerSeries.mk (fun n => r n * ρ^n)
      coeff n (R - C (1/2) * R^2) = ∑ k ∈ range (n+1), c k / k * coeff n (P^k)) :
    ∃ Cr Cu : ℝ, 0 < Cr ∧ 0 < Cu ∧
      Tendsto (fun n : ℕ => r n * ρ ^ n * (n : ℝ) ^ (3/2 : ℝ)) atTop (𝓝 Cr) ∧
      Tendsto (fun n : ℕ => u n * ρ ^ n * (n : ℝ) ^ (5/2 : ℝ)) atTop (𝓝 Cu) := by
  obtain ⟨A,hA,hc1,hc2⟩ := stirling_limits
  let f := fun n k : ℕ => coeff n (P^k)
  have hf : ∀ n k, 0 ≤ f n k := by
    intro n k
    change 0 ≤ coeff n (P^k)
    induction k generalizing n with
    | zero => rw [pow_zero, coeff_one]; split <;> simp
    | succ k ih =>
      rw [pow_succ, coeff_mul]
      exact sum_nonneg fun p _ => mul_nonneg (ih p.1) (hP p.2)
  have hren := renew P μ hP h0 hps hpm hm'
  have ht := exponential_tails P μ hP hps hpm hx
  have hr' := mixture c (3/2) A μ (by norm_num) (by norm_num) hm
    (by simpa only [hc] using hc1) f hf hren ht
  have hu' := mixture (fun k : ℕ => c k / k) (5/2) A μ (by norm_num) (by norm_num) hm
    (by simpa only [hc] using hc2) f hf hren ht
  have hm0 : 0 < μ := by linarith
  refine ⟨A * μ^(3/2:ℝ) / μ, A * μ^(5/2:ℝ) / μ, by positivity, by positivity, ?_, ?_⟩
  · simpa only [hcr, f] using hr'
  · have ht' := hu'.add ((diagonal r ρ hr hρ h1 hs).div_const 2)
    rw [zero_div, add_zero] at ht'
    apply ht'.congr'
    filter_upwards with n
    rw [dissymmetry r u ρ hd n, hcu n]
    dsimp only [f]
    ring

end Walsh.Otter

