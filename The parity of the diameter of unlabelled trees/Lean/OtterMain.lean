import OtterGrowth
import OtterLimit
import OtterCoeff
import OtterSubst
import OtterLaw
import OtterPower
import OtterCayley
/-!
Otter asymptotics, proved from the multiset recurrence for rooted trees and
the dissymmetry formula for free trees. The proof replaces singularity analysis
by a positive mixture of Cayley coefficients over a lattice renewal process.
-/

open Filter Topology PowerSeries Finset

namespace Walsh.Otter

theorem otter
    (r u : ℕ → ℝ) (h0 : r 0 = 0) (h1 : r 1 = 1) (hr : ∀ n, 0 ≤ r n)
    (hrec : ∀ n : ℕ, (n:ℝ) * r (n+1) =
      ∑ k ∈ Finset.range n, r (n-k) * (∑ d ∈ (k+1).divisors, (d:ℝ) * r d))
    (hd : ∀ n : ℕ, 2*u n = 2*r n + (if Even n then r (n/2) else 0) -
      ∑ k ∈ Finset.range (n+1), r k * r (n-k)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasSum (fun k => r k * ρ ^ k) 1 ∧
      ∃ Cr Cu : ℝ, 0 < Cr ∧ 0 < Cu ∧
        Tendsto (fun n : ℕ => r n * ρ ^ n * (n : ℝ) ^ (3/2 : ℝ)) atTop (𝓝 Cr) ∧
        Tendsto (fun n : ℕ => u n * ρ ^ n * (n : ℝ) ^ (5/2 : ℝ)) atTop (𝓝 Cu) := by
  have hformal (x : ℝ) :
      weighted r x = C x * X * subst (weighted r x + weighted (H r) x) (exp ℝ) := by
    rw [weighted_eq]
    exact rootedExp r h0 h1 hrec x
  obtain ⟨ρ,hρ,hρ',hs,hn⟩ := critical r h0 hr hformal
  have hlt : ρ < 1 := by linarith
  refine ⟨ρ,hρ,hlt,hs,?_⟩
  let F := weighted (H r) ρ
  have hf0 : coeff 0 F = 0 := by rw [show F = weighted (H r) ρ from rfl,
    coeff_weighted, H_zero h0, zero_mul]
  have hfn : ∀ n, 0 ≤ coeff n F := by
    intro n
    simp only [F, coeff_weighted]
    exact mul_nonneg (H_nonneg h0 hr n) (pow_nonneg hρ.le n)
  have hfx : ∃ x > (1 : ℝ), Summable (fun n => coeff n F * x^n) := by
    obtain ⟨y,hy,hys,hy'⟩ := extension_point hρ hlt
    refine ⟨y/ρ, (one_lt_div hρ).mpr hy, ?_⟩
    have hz := H_summable h0 hr hρ hs.summable (hρ.trans hy) hys hy'
    exact hz.congr fun n => by
      simp only [F,coeff_weighted,mul_assoc,← mul_pow,mul_div_cancel₀ y hρ.ne']
  obtain ⟨hfm,hfm'⟩ := H_moment h0 hr hρ hρ' hs
  obtain ⟨hp,hp0,hps,⟨μ,hm,hm',hpm⟩,hx⟩ := law ρ F hρ hf0 hfn hfx
    (by simpa only [F, coeff_weighted, mul_assoc] using hfm)
    (by simpa only [F, coeff_weighted, mul_assoc] using hfm')
    (by simpa only [F, coeff_weighted] using hn)
  let P := C (ρ * Real.exp 1) * X * subst F (exp ℝ)
  have hr0 : coeff 0 (weighted r ρ) = 0 := by rw [coeff_weighted, h0, zero_mul]
  have hsub : weighted r ρ = subst P cayley :=
    rooted_subst_aux cayley cayley_eq _ F ρ hr0 hf0 (hformal ρ)
  have hh := mixture_coeff (weighted r ρ) P cayley hp0 hsub
  apply limit_mixture r u ρ hr hρ hlt hs hd P hp hp0 hps μ hm hm' hpm hx cayleyCoeff
  · intro k
    rfl
  · intro n
    rw [← coeff_weighted, (hh n).1]
    simp only [cayley,coeff_mk]
  · intro n
    simpa only [weighted, cayley_unroot] using (hh n).2

end Walsh.Otter

