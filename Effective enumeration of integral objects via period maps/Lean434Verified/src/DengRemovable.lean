import DengGrowth
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.NumberTheory.Transcendence.Geo.An.Hadamard
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Removal of sub-polar growth at weight zero

The estimate is on the punctured germ only. In particular the value of a
representative at the missing point is arbitrary, and no bound on the
representative itself is assumed.
-/

noncomputable section
open Filter Topology Metric Set Asymptotics
namespace Positive.Active.Deng

variable {F : Type*} [NormedAddCommGroup F]

section Disc
variable {f : ℂ → F} {ε C : ℝ}

/-- A single negative power strictly below the polar threshold suffices.
This is the little-o condition for the Banach-valued removal theorem. -/
theorem isLittleO_sub_inv_of_rpow (hε : ε < 1)
    (hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z‖ ≤ C * ‖z‖ ^ (-ε)) :
    (fun z => f z - f 0) =o[𝓝[≠] (0 : ℂ)] fun z => (z - 0)⁻¹ := by
  have hn : Tendsto (norm : ℂ → ℝ) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun z : ℂ => C * ‖z‖ ^ (-ε + 1) + ‖f 0‖ * ‖z‖)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hn.rpow_const_nhds_zero (show 0 < -ε + 1 by linarith)).const_mul C).add
        (hn.const_mul ‖f 0‖)
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [hb, hp.eventually_lt_const hc, self_mem_nhdsWithin] with z hz hlt hne
  have hpos := norm_pos_iff.mpr (show z ≠ 0 from hne)
  rw [sub_zero, norm_inv, ← div_eq_mul_inv, le_div_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add_left hz _)) hpos.le).trans ?_
  rw [add_mul, mul_assoc, ← Real.rpow_add_one hpos.ne']
  exact hlt.le

variable [NormedSpace ℂ F] [CompleteSpace F] {s : Set ℂ} {R : ℝ}

/-- Removal on any neighbourhood, keeping all values except at zero. -/
theorem removable_of_rpow (hs : s ∈ 𝓝 (0 : ℂ)) (hf : DifferentiableOn ℂ f (s \ {0}))
    (hε : ε < 1) (hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z‖ ≤ C * ‖z‖ ^ (-ε)) :
    DifferentiableOn ℂ (Function.update f 0 (limUnder (𝓝[≠] 0) f)) s :=
  Complex.differentiableOn_update_limUnder_of_isLittleO hs hf
    (isLittleO_sub_inv_of_rpow hε hb)

/-- A weight-zero holomorphic function extends on the entire original disc. -/
theorem Slow.removable (h : Slow (𝓝[≠] (0 : ℂ)) norm (norm ∘ f)) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R \ {0})) :
    AnalyticOnNhd ℂ (Function.update f 0 (limUnder (𝓝[≠] 0) f)) (ball 0 R) := by
  obtain ⟨C, -, hb⟩ := h (1 / 2) (by norm_num)
  exact (removable_of_rpow (ball_mem_nhds _ hR) hf (show (1 : ℝ) / 2 < 1 by norm_num)
    (C := C) hb).analyticOnNhd isOpen_ball

/-- The scalar factor need only be bounded on the punctured germ; holomorphy
is required of the product, not of its two factors separately. -/
theorem Slow.removable_smul (h : Slow (𝓝[≠] (0 : ℂ)) norm (norm ∘ f))
    {a : ℂ → ℂ} {B : ℝ} (hB : 0 < B) (ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖a z‖ ≤ B)
    (hR : 0 < R) (hf : DifferentiableOn ℂ (fun z => a z • f z) (ball 0 R \ {0})) :
    ∃ g : ℂ → F, AnalyticOnNhd ℂ g (ball 0 R) ∧
      EqOn g (fun z => a z • f z) (ball 0 R \ {0}) := by
  have hg : Slow (𝓝[≠] (0 : ℂ)) norm (norm ∘ (fun z => a z • f z)) := by
    simp only [Function.comp_def, norm_smul]
    exact h.bounded_mul (b := fun z => ‖a z‖) hB ha (.of_forall fun _ => norm_nonneg _)
  exact ⟨_, hg.removable hR hf, fun z hz => Function.update_of_ne hz.2 _ _⟩

end Disc

section Branch
open OAI.NumberTheory.Transcendence.Analytic
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℂ F] [CompleteSpace F] {x : E} {q : E → ℂ} {f : E → F}

/-- Before division, multiplication by the local equation kills sub-polar
singularities even at crossings. The product is zero on the entire zero set.
Analyticity follows by restricting to lines, including lines in the divisor. -/
theorem analyticAt_smul_of_rpow (hq : AnalyticAt ℂ q x)
    (hf : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ f y)
    {ε C : ℝ} (hε : ε < 1)
    (hb : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, ‖f y‖ ≤ C * ‖q y‖ ^ (-ε)) :
    AnalyticAt ℂ (fun y => q y • f y) x := by
  rw [eventually_nhdsWithin_iff] at hf hb
  let u (y : E) := q y • f y
  have hreg : ∀ᶠ y in 𝓝 x, q y ≠ 0 → AnalyticAt ℂ u y := by
    filter_upwards [hq.eventually_analyticAt, hf] with y hy hfy hn
    exact hy.smul (hfy hn)
  have hp : 0 < -ε + 1 := by linarith
  have hbound : ∀ᶠ y in 𝓝 x, ‖u y‖ ≤ C * ‖q y‖ ^ (-ε + 1) := by
    filter_upwards [hb] with y hy
    by_cases hn : q y = 0
    · simp [u, hn, Real.zero_rpow hp.ne']
    rw [Real.rpow_add_one (norm_ne_zero_iff.mpr hn), ← mul_assoc]
    dsimp only [u]
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hy hn) (norm_nonneg _)
  apply analyticAt_of_lines
  filter_upwards [hq.eventually_analyticAt, eventually_eventually_nhds.mpr hreg,
    eventually_eventually_nhds.mpr hbound] with y hy hreg' hb'
  have hc : ContinuousAt u y := by
    by_cases h0 : q y = 0
    · have hn : Tendsto (fun z => ‖q z‖) (𝓝 y) (𝓝 0) := by
        simpa only [h0, norm_zero] using hy.continuousAt.tendsto.norm
      have ht := (hn.rpow_const_nhds_zero hp).const_mul C
      rw [mul_zero] at ht
      rw [ContinuousAt, show u y = 0 by simp [u, h0], tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (.of_forall fun _ => norm_nonneg _) hb'
    exact (hreg'.self_of_nhds h0).continuousAt
  refine ⟨hc, fun v => ?_⟩
  let l (t : ℂ) := y + t • v
  have hl (t) : AnalyticAt ℂ l t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hl0 : l 0 = y := by simp [l]
  change DifferentiableAt ℂ (u ∘ l) 0
  rcases (hy.comp_of_eq (hl 0) hl0).eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · refine (analyticAt_const (v := (0 : F))).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [hz] with t ht
    change q (l t) • f (l t) = 0
    rw [show q (l t) = 0 from ht, zero_smul]
  · have ht : Tendsto l (𝓝[≠] 0) (𝓝 y) := by
      rw [← hl0]
      exact (hl 0).continuousAt.continuousWithinAt
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ (hc.comp_of_eq (hl 0).continuousAt hl0)).differentiableAt
    filter_upwards [hz, ht.eventually hreg'] with t hne ht'
    exact ((ht' hne).comp (hl t)).differentiableAt

/-- Analytic division by a smooth branch. Straighten the equation by a map
whose derivative is the identity, then take a divided difference in the
normal direction. Only the product, not the quotient, is assumed analytic. -/
theorem extend_of_analyticAt_smul (hq : AnalyticAt ℂ q x) (h0 : q x = 0)
    (hd : fderiv ℂ q x ≠ 0) (hu : AnalyticAt ℂ (fun y => q y • f y) x) :
    ∃ g : E → F, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y | q y ≠ 0}] x] f := by
  let D := fderiv ℂ q x
  obtain ⟨w, hw⟩ : ∃ w, D w ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  let v := (D w)⁻¹ • w
  have hv : D v = 1 := by simp [v, map_smul, hw]
  let φ (y : E) := y + (q y - D y) • v
  have hφ : AnalyticAt ℂ φ x :=
    analyticAt_id.add ((hq.sub (D.analyticAt _)).smul analyticAt_const)
  have hD (y : E) : D (φ y) = q y := by simp [φ, map_smul, hv]
  let I := ContinuousLinearEquiv.refl ℂ E
  have hder : HasFDerivAt φ (I : E →L[ℂ] E) x := by
    have he : HasFDerivAt (q - (D : E → ℂ)) (0 : E →L[ℂ] ℂ) x := by
      simpa only [D, sub_self] using hq.differentiableAt.hasFDerivAt.sub D.hasFDerivAt
    have hz : (0 : E →L[ℂ] ℂ).smulRight v = 0 := by ext; simp
    simpa only [hz, add_zero] using! (hasFDerivAt_id (𝕜 := ℂ) x).add (he.smul_const v)
  let _ := FiniteDimensional.complete ℂ E
  have hc := hφ.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  let ψ := hc.localInverse hder pn
  have hψ : AnalyticAt ℂ ψ (φ x) := (hc.to_localInverse hder pn).analyticAt
  have hL : ∀ᶠ y in 𝓝 x, ψ (φ y) = y := (hc.hasStrictFDerivAt' hder pn).eventually_left_inverse
  have hR : ∀ᶠ t in 𝓝 (φ x), φ (ψ t) = t := (hc.hasStrictFDerivAt' hder pn).eventually_right_inverse
  let p (y : E) := φ y - q y • v
  have hp : AnalyticAt ℂ p x := hφ.sub (hq.smul analyticAt_const)
  have hpx : p x = φ x := by simp [p, h0]
  have ht : Tendsto p (𝓝 x) (𝓝 (φ x)) := hpx ▸ hp.continuousAt.tendsto
  let U (t : E) := q (ψ t) • f (ψ t)
  have hU : AnalyticAt ℂ U (φ x) := hu.comp_of_eq hψ hL.self_of_nhds
  let g (y : E) := divDiff U (φ y) (p y) v
  have hg : AnalyticAt ℂ g x :=
    ((ContinuousLinearMap.apply ℂ F v).analyticAt _).comp
      ((divDiff_analyticAt hU).comp_of_eq (hφ.prod hp) (Prod.ext rfl hpx))
  refine ⟨g, hg, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hL, ht.eventually hR,
    (hφ.continuousAt.tendsto.prodMk_nhds ht).eventually (divDiff_eventually hU)]
    with y hy he hdiff hne
  have hq0 : q (ψ (p y)) = 0 := by
    rw [← hD, he]
    simp [p, map_smul, hv, hD]
  have hsub : φ y - p y = q y • v := sub_sub_cancel _ _
  change divDiff U (φ y) (p y) (φ y - p y) = U (φ y) - U (p y) at hdiff
  rw [hsub, map_smul] at hdiff
  have hsmul : q y • g y = q y • f y := by
    simpa only [U, hy, hq0, zero_smul, sub_zero] using hdiff
  exact smul_right_injective F (show q y ≠ 0 from hne) hsmul

/-- Joint holomorphic extension of a slow section across a smooth local
hypersurface in any finite-dimensional complex normed space. -/
theorem Slow.removable_smooth
    (h : Slow (𝓝[{y | q y ≠ 0}] x) (norm ∘ q) (norm ∘ f))
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) (hd : fderiv ℂ q x ≠ 0)
    (hf : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ f y) :
    ∃ g : E → F, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y | q y ≠ 0}] x] f := by
  obtain ⟨C, -, hb⟩ := h (1 / 2) (by norm_num)
  exact extend_of_analyticAt_smul hq h0 hd (analyticAt_smul_of_rpow hq hf
    (show (1 : ℝ) / 2 < 1 by norm_num) (C := C) hb)

#print axioms extend_of_analyticAt_smul
#print axioms Slow.removable_smooth

#print axioms analyticAt_smul_of_rpow
end Branch

#print axioms isLittleO_sub_inv_of_rpow
#print axioms removable_of_rpow
#print axioms Slow.removable
#print axioms Slow.removable_smul
end Positive.Active.Deng
end
