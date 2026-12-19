import DengHolomorphicGerm
import Mathlib.Analysis.Analytic.Constructions

/-! # Removing the singularities of frame coefficients in Deng (6.3)

The metric fibres, frame and dual frame need only live on the complement.
The dual operator norms may grow like negative powers of the local equation
of orders strictly less than one, different for different indices. This is
an input about the metric, not a consequence of zero weight of the section.
The coefficients are required to be holomorphic only off the divisor.
-/
noncomputable section
open Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
namespace Positive.Active.Deng

variable {ι X : Type*} [Fintype ι] {l : Filter X} {r : X → ℝ}
  {V : X → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {σ : (p : X) → V p} {frame : ι → (p : X) → V p}
  {dual : ι → (p : X) → V p →L[ℂ] ℂ}

section Estimates
variable [DecidableEq ι] {u : ι → X → ℂ}

/-- A dual frame recovers each coefficient, with no norm comparison assumed. -/
theorem dualFrame_eval {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    {v : ι → F} {d : ι → F →L[ℂ] ℂ}
    (hd : ∀ i j, d i (v j) = if i = j then 1 else 0) (a : ι → ℂ) (i : ι) :
    d i (∑ j, a j • v j) = a i := by
  simp [map_sum, map_smul, hd, mul_ite]

/-- The norm estimate is pointwise in the varying metric fibre. -/
theorem dualFrame_coefficient_le
    (hframe : ∀ᶠ p in l, σ p = ∑ j, u j p • frame j p)
    (hdual : ∀ᶠ p in l, ∀ i j, dual i p (frame j p) = if i = j then 1 else 0) (i : ι) :
    ∀ᶠ p in l, ‖u i p‖ ≤ ‖dual i p‖ * ‖σ p‖ := by
  filter_upwards [hframe, hdual] with p hp hdp
  have he : dual i p (σ p) = u i p := by
    rw [hp]
    exact dualFrame_eval (v := fun j => frame j p) (d := fun j => dual j p)
      hdp (fun j => u j p) i
  rw [← he]
  exact (dual i p).le_opNorm _

/-- Bounded duals preserve the full zero-weight estimate. -/
theorem Slow.dualFrame_coefficients
    (hσ : Slow l r (fun p => ‖σ p‖)) {B : ℝ} (hB : 0 < B)
    (hb : ∀ i, ∀ᶠ p in l, ‖dual i p‖ ≤ B)
    (hframe : ∀ᶠ p in l, σ p = ∑ j, u j p • frame j p)
    (hdual : ∀ᶠ p in l, ∀ i j, dual i p (frame j p) = if i = j then 1 else 0) (i : ι) :
    Slow l r (fun p => ‖u i p‖) :=
  (hσ.bounded_mul (b := fun p => ‖dual i p‖) hB (hb i)
    (.of_forall fun _ => norm_nonneg _)).mono (dualFrame_coefficient_le hframe hdual i)

/-- Subpolynomial duals still preserve zero weight by splitting the exponent. -/
theorem Slow.dualFrame_coefficients_slow
    (hσ : Slow l r (fun p => ‖σ p‖)) (hr : ∀ᶠ p in l, 0 < r p)
    (hb : ∀ i, Slow l r (fun p => ‖dual i p‖))
    (hframe : ∀ᶠ p in l, σ p = ∑ j, u j p • frame j p)
    (hdual : ∀ᶠ p in l, ∀ i j, dual i p (frame j p) = if i = j then 1 else 0) (i : ι) :
    Slow l r (fun p => ‖u i p‖) :=
  ((hb i).mul hσ hr (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)).mono
    (dualFrame_coefficient_le hframe hdual i)

/-- For removal, the dual need not be zero-weight. Spend half of the gap
between its growth exponent and one on the section's zero-weight estimate. -/
theorem Slow.dualFrame_coefficients_rpow
    (hσ : Slow l r (fun p => ‖σ p‖)) (hr : ∀ᶠ p in l, 0 < r p)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in l, ‖dual i p‖ ≤ B * r p ^ (-α))
    (hframe : ∀ᶠ p in l, σ p = ∑ j, u j p • frame j p)
    (hdual : ∀ᶠ p in l, ∀ i j, dual i p (frame j p) = if i = j then 1 else 0) (i : ι) :
    ∃ ε C : ℝ, ε < 1 ∧ 0 < C ∧ ∀ᶠ p in l, ‖u i p‖ ≤ C * r p ^ (-ε) := by
  obtain ⟨α, B, hα, hB, hd⟩ := hb i
  obtain ⟨A, hA, hs⟩ := hσ ((1 - α) / 2) (half_pos (sub_pos.mpr hα))
  refine ⟨α + (1 - α) / 2, B * A, by linarith, mul_pos hB hA, ?_⟩
  filter_upwards [dualFrame_coefficient_le hframe hdual i, hr, hd, hs] with p hc hp hdp hsp
  refine (hc.trans (mul_le_mul hdp hsp (norm_nonneg _) ((norm_nonneg _).trans hdp))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add hp, neg_add]

end Estimates

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {q : E → ℂ} {c : ι → E → ℂ}
local instance : CompleteSpace E := FiniteDimensional.complete ℂ E
local instance : Plots E := Plots.ofComplex E
local instance : IsHolModel E := isHolModel_ofComplex E

/-- Simultaneous extension on one neighbourhood. The growth exponents need
not be uniform in the coordinates. -/
theorem coefficient_vector_extension_of_rpow
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) (hd : fderiv ℂ q x ≠ 0)
    (hc : ∀ i, ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ (c i) y)
    (hb : ∀ i, ∃ ε C : ℝ, ε < 1 ∧ 0 < C ∧
      ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, ‖c i y‖ ≤ C * ‖q y‖ ^ (-ε)) :
    ∃ g : E → ι → ℂ, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y | q y ≠ 0}] x] (fun y i => c i y) := by
  have he (i : ι) : ∃ f : E → ℂ, AnalyticAt ℂ f x ∧ f =ᶠ[𝓝[{y | q y ≠ 0}] x] c i := by
    obtain ⟨ε, C, hε, -, hi⟩ := hb i
    exact extend_of_analyticAt_smul hq h0 hd (analyticAt_smul_of_rpow hq (hc i) hε (C := C) hi)
  choose f hf heq using he
  refine ⟨fun y i => f i y, AnalyticAt.pi hf, ?_⟩
  have hall : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, ∀ i, f i y = c i y := eventually_all.mpr heq
  exact hall.mono fun _ hy => funext hy

variable [DecidableEq ι] {π : X → E}

/-- The image filter is the full punctured germ, not just one transverse
curve. For data on the chart itself one can take `π = id`. -/
theorem Slow.dualFrame_coefficients_extend
    (hσ : Slow l (fun p => ‖q (π p)‖) (fun p => ‖σ p‖))
    (hπ : map π l = 𝓝[{y | q y ≠ 0}] x)
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) (hd : fderiv ℂ q x ≠ 0)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in l, ‖dual i p‖ ≤ B * ‖q (π p)‖ ^ (-α))
    (hframe : ∀ᶠ p in l, σ p = ∑ j, c j (π p) • frame j p)
    (hdual : ∀ᶠ p in l, ∀ i j, dual i p (frame j p) = if i = j then 1 else 0)
    (hc : ∀ i, ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ (c i) y) :
    ∃ g : E → ι → ℂ, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y | q y ≠ 0}] x] (fun y i => c i y) := by
  have hr : ∀ᶠ p in l, 0 < ‖q (π p)‖ := by
    have hn : ∀ᶠ y in map π l, q y ≠ 0 := hπ.symm ▸ self_mem_nhdsWithin
    exact (eventually_map.mp hn).mono fun _ hy => norm_pos_iff.mpr hy
  apply coefficient_vector_extension_of_rpow hq h0 hd hc
  intro i
  obtain ⟨ε, C, hε, hC, hbound⟩ := hσ.dualFrame_coefficients_rpow
    (u := fun j p => c j (π p)) hr hb hframe hdual i
  refine ⟨ε, C, hε, hC, ?_⟩
  rw [← hπ, eventually_map]
  exact hbound

/-- The extended vector defines a unique tuple of holomorphic germs; equality
holds simultaneously for all coordinates on the punctured neighbourhood. -/
theorem Slow.existsUnique_dualFrame_germs
    (hσ : Slow l (fun p => ‖q (π p)‖) (fun p => ‖σ p‖))
    (hπ : map π l = 𝓝[{y | q y ≠ 0}] x)
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) (hd : fderiv ℂ q x ≠ 0)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in l, ‖dual i p‖ ≤ B * ‖q (π p)‖ ^ (-α))
    (hframe : ∀ᶠ p in l, σ p = ∑ j, c j (π p) • frame j p)
    (hdual : ∀ᶠ p in l, ∀ i j, dual i p (frame j p) = if i = j then 1 else 0)
    (hc : ∀ i, ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ (c i) y) :
    ∃! a : ι → HolOs x, ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, ∀ i, (a i).rep y = c i y := by
  obtain ⟨g, hg, he⟩ := hσ.dualFrame_coefficients_extend hπ hq h0 hd hb hframe hdual hc
  let a (i : ι) : HolOs x := holGerm x (fun y => g y i)
  have ha (i : ι) : (a i).rep =ᶠ[𝓝[{y | q y ≠ 0}] x] c i := by
    have hi : AnalyticAt ℂ (fun y => g y i) x :=
      (analyticAt_pi_iff (f := fun j y => g y j)).mp hg i
    exact ((rep_holGerm (holAt_of_analyticAt hi)).filter_mono nhdsWithin_le_nhds).trans
      (he.mono fun _ hy => congrFun hy i)
  refine ⟨a, eventually_all.mpr ha, ?_⟩
  intro b hb'
  funext i
  have hi : (b i).rep =ᶠ[𝓝[{y | q y ≠ 0}] x] c i := eventually_all.mp hb' i
  exact holOs_extension_unique hq hd (hi.trans (ha i).symm)

/-- In the presentation used by `ZeroWeight`, the section takes values in a
trivialization `G` and its norm is measured only after applying `m p`. The
unique expansion below is in `G` itself, not just in the measured fibre.
Neither injectivity of `m p` on all of `G` nor a boundary metric is needed. -/
theorem Slow.existsUnique_dualFrame_expansion
    {G : Type*} [AddCommMonoid G] [Module ℂ G]
    {s : X → G} {v : ι → X → G} {m : (p : X) → G →ₗ[ℂ] V p}
    (hσ : Slow l (fun p => ‖q (π p)‖) (fun p => ‖m p (s p)‖))
    (hπ : map π l = 𝓝[{y | q y ≠ 0}] x)
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) (hd : fderiv ℂ q x ≠ 0)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in l, ‖dual i p‖ ≤ B * ‖q (π p)‖ ^ (-α))
    (hframe : ∀ᶠ p in l, s p = ∑ j, c j (π p) • v j p)
    (hdual : ∀ᶠ p in l, ∀ i j, dual i p (m p (v j p)) = if i = j then 1 else 0)
    (hc : ∀ i, ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ (c i) y) :
    ∃! a : ι → HolOs x, ∀ᶠ p in l, s p = ∑ j, (a j).rep (π p) • v j p := by
  have measured (p : X) (u : ι → ℂ) (he : s p = ∑ j, u j • v j p) :
      m p (s p) = ∑ j, u j • m p (v j p) := by
    rw [he, map_sum]
    simp only [map_smul]
  have hm := hframe.mono fun p hp => measured p (fun j => c j (π p)) hp
  obtain ⟨a, ha, hu⟩ := Slow.existsUnique_dualFrame_germs
    (σ := fun p => m p (s p)) (frame := fun j p => m p (v j p)) hσ hπ hq h0 hd hb hm hdual hc
  refine ⟨a, ?_, ?_⟩
  · rw [← hπ, eventually_map] at ha
    filter_upwards [hframe, ha] with p hp hap
    rw [hp]
    exact Finset.sum_congr rfl fun j _ => by rw [hap j]
  · intro b hrep
    apply hu
    rw [← hπ, eventually_map]
    filter_upwards [hm, hdual, hrep] with p hp hdp hr
    intro i
    have he := measured p (fun j => (b j).rep (π p)) hr
    have eval := dualFrame_eval (v := fun j => m p (v j p)) (d := fun j => dual j p) hdp
    exact (eval (fun j => (b j).rep (π p)) i).symm.trans
      ((congrArg (dual i p) (he.symm.trans hp)).trans (eval (fun j => c j (π p)) i))

end Smooth

#print axioms Slow.dualFrame_coefficients
#print axioms Slow.dualFrame_coefficients_slow
#print axioms Slow.dualFrame_coefficients_rpow
#print axioms Slow.dualFrame_coefficients_extend
#print axioms Slow.existsUnique_dualFrame_germs
#print axioms Slow.existsUnique_dualFrame_expansion
end Positive.Active.Deng
end
