import DengRemovable
import DengHolomorphicFrame
import OAI.NumberTheory.Transcendence.Geo.An.HolOs
import OAI.NumberTheory.Transcendence.Geo.An.Immersion
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! HolOs germs of zero-weight functions across a regular analytic hypersurface. -/
noncomputable section
open Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
namespace Positive.Active.Deng

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {x : E} {q f : E → ℂ}
local instance : CompleteSpace E := FiniteDimensional.complete ℂ E
local instance : Plots E := Plots.ofComplex E
local instance : IsHolModel E := isHolModel_ofComplex E

omit [FiniteDimensional ℂ E] in
/-- A regular analytic hypersurface has nonzero points arbitrarily close to its centre. -/
theorem frequently_ne_zero_of_fderiv_ne_zero
    (hd : fderiv ℂ q x ≠ 0) : ∃ᶠ y in 𝓝 x, q y ≠ 0 := by
  by_contra hn
  have hz : ∀ᶠ y in 𝓝 x, q y = 0 := by
    filter_upwards [Filter.not_frequently.mp hn] with y hy
    exact not_ne_iff.mp hy
  have hc : HasFDerivAt (fun _ : E => (0 : ℂ)) (0 : E →L[ℂ] ℂ) x :=
    hasFDerivAt_const _ _
  have hder : HasFDerivAt q 0 x := hc.congr_of_eventuallyEq hz
  exact hd hder.fderiv

/-- Transfer a slow-growth estimate across comparable local equations. -/
theorem Slow.change_radius {X : Type*} {l : Filter X} {r s d : X → ℝ}
    (h : Slow l r d) (hs : ∀ᶠ x in l, 0 < s x) {C : ℝ} (hC : 0 < C)
    (hrs : ∀ᶠ x in l, s x ≤ C * r x) : Slow l s d := by
  exact h.pullback_dvd tendsto_id hC Nat.one_pos hs (hrs.mono fun x hx => by
    simpa only [pow_one] using hx)

theorem Slow.change_radius_iff {X : Type*} {l : Filter X} {r s d : X → ℝ}
    (hr : ∀ᶠ x in l, 0 < r x) (hs : ∀ᶠ x in l, 0 < s x)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hrs : ∀ᶠ x in l, s x ≤ C * r x) (hsr : ∀ᶠ x in l, r x ≤ D * s x) :
    Slow l r d ↔ Slow l s d := by
  exact ⟨fun h => h.change_radius hs hC hrs, fun h => h.change_radius hr hD hsr⟩

/-- A zero-weight holomorphic function on a punctured complex chart determines a
holomorphic germ at a regular point of the boundary hypersurface. -/
theorem Slow.exists_holOs_extension
    (h : Slow (𝓝[{y | q y ≠ 0}] x) (norm ∘ q) (norm ∘ f))
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) (hd : fderiv ℂ q x ≠ 0)
    (hf : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ f y) :
    ∃ a : HolOs x, a.rep =ᶠ[𝓝[{y | q y ≠ 0}] x] f := by
  obtain ⟨g, hg, hgf⟩ := h.removable_smooth hq h0 hd hf
  let a : HolOs x := holGerm x g
  have hHol : HolAt g x := holAt_of_analyticAt hg
  refine ⟨a, ?_⟩
  exact (rep_holGerm hHol).filter_mono nhdsWithin_le_nhds |>.trans hgf

/-- Two analytic extensions agreeing on the punctured germ are the same HolOs germ.
The proof uses an open nonzero point and the identity theorem on a connected ball. -/
theorem holOs_extension_unique
    (hq : AnalyticAt ℂ q x) (hd : fderiv ℂ q x ≠ 0)
    {a b : HolOs x} (hab : a.rep =ᶠ[𝓝[{y | q y ≠ 0}] x] b.rep) : a = b := by
  have ha : AnalyticAt ℂ a.rep x := holAt_iff.mp a.holAt_rep
  have hb : AnalyticAt ℂ b.rep x := holAt_iff.mp b.holAt_rep
  have hae := ha.eventually_analyticAt
  have hbe := hb.eventually_analyticAt
  have hEq := (eventually_nhdsWithin_iff.mp hab)
  have hAll : ∀ᶠ y in 𝓝 x,
      AnalyticAt ℂ q y ∧ AnalyticAt ℂ a.rep y ∧ AnalyticAt ℂ b.rep y ∧ (q y ≠ 0 → a.rep y = b.rep y) := by
    filter_upwards [hq.eventually_analyticAt, hae, hbe, hEq] with y hq yha yhb h
    exact ⟨hq, yha, yhb, h⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hAll
  have hfreq := frequently_ne_zero_of_fderiv_ne_zero hd
  obtain ⟨z, hqz, hzball⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds x hr)).exists
  have hz : z ∈ Metric.ball x r := hzball
  have hqnear := (hball hz).1.continuousAt.eventually_ne hqz
  have hzeq : ∀ᶠ y in 𝓝 z, a.rep y = b.rep y := by
    filter_upwards [hqnear, Metric.isOpen_ball.mem_nhds hz] with y hy hby
    have hyx : y ∈ Metric.ball x r := hby
    exact (hball hyx).2.2.2 hy
  have haOn : AnalyticOnNhd ℂ a.rep (Metric.ball x r) := fun y hy => (hball hy).2.1
  have hbOn : AnalyticOnNhd ℂ b.rep (Metric.ball x r) := fun y hy => (hball hy).2.2.1
  have hpre : IsPreconnected (Metric.ball x r) := (convex_ball x r).isPreconnected
  have hall := haOn.eqOn_of_preconnected_of_eventuallyEq hbOn hpre hz hzeq
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x r := Metric.ball_mem_nhds x hr
  have hgh : a.rep =ᶠ[𝓝 x] b.rep := hmem.mono fun y hy => hall hy
  exact HolOs.ext_rep hgh

/-- Shrinking the chart or changing the punctured representative does not change the
extension germ, provided the representatives agree on the resulting punctured germ. -/
theorem holOs_extension_unique_of_shrink
    (hq : AnalyticAt ℂ q x) (hd : fderiv ℂ q x ≠ 0)
    {f g : E → ℂ} {a b : HolOs x}
    (ha : a.rep =ᶠ[𝓝[{y | q y ≠ 0}] x] f)
    (hb : b.rep =ᶠ[𝓝[{y | q y ≠ 0}] x] g)
    (hfg : f =ᶠ[𝓝[{y | q y ≠ 0}] x] g) : a = b := by
  apply holOs_extension_unique hq hd
  exact ha.trans (hfg.trans hb.symm)

omit [FiniteDimensional ℂ E] [NormedSpace ℂ E] in
/-- Pulling a chart estimate back to a punctured complex disc is valid when the
chart equation has a quantitative lower bound along that disc. For a transverse
normal disc, the simple-zero factorization of `q ∘ γ` supplies this hypothesis. -/
theorem Slow.along_punctured_curve {γ : ℂ → E}
    (h : Slow (𝓝[{y | q y ≠ 0}] x) (norm ∘ q) (norm ∘ f))
    (ht : Tendsto γ (𝓝[≠] (0 : ℂ)) (𝓝[{y | q y ≠ 0}] x))
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N)
    (hlower : ∀ᶠ t in 𝓝[≠] (0 : ℂ), c * ‖t‖ ^ N ≤ ‖q (γ t)‖) :
    Slow (𝓝[≠] (0 : ℂ)) norm (fun t => ‖f (γ t)‖) := by
  have hpos : ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < ‖t‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact norm_pos_iff.mpr (show t ≠ 0 from ht)
  exact h.pullback ht hc hN hpos hlower

omit [FiniteDimensional ℂ E] in
/-- The one-variable removal theorem on an actual punctured chart. Holomorphy of
the restricted function follows by composition on the entire punctured disc;
no boundary extension is assumed. -/
theorem removable_along_chart {γ : ℂ → E} {R : ℝ}
    (h : Slow (𝓝[≠] (0 : ℂ)) norm (fun t => ‖f (γ t)‖))
    (hR : 0 < R)
    (hγ : ∀ t ∈ Metric.ball (0 : ℂ) R \ {0}, AnalyticAt ℂ γ t)
    (hf : ∀ t ∈ Metric.ball (0 : ℂ) R \ {0}, AnalyticAt ℂ f (γ t)) :
    AnalyticOnNhd ℂ (Function.update (f ∘ γ) 0
      (limUnder (𝓝[≠] (0 : ℂ)) (f ∘ γ))) (Metric.ball (0 : ℂ) R) := by
  have hdiff : DifferentiableOn ℂ (f ∘ γ) (Metric.ball (0 : ℂ) R \ {0}) := by
    intro t ht
    exact ((hf t ht).comp (hγ t ht)).differentiableAt.differentiableWithinAt
  exact h.removable hR hdiff

/-- Existence and uniqueness of the zero-weight extension as a genuine holomorphic germ. -/
theorem Slow.existsUnique_holOs_extension
    (h : Slow (𝓝[{y | q y ≠ 0}] x) (norm ∘ q) (norm ∘ f))
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) (hd : fderiv ℂ q x ≠ 0)
    (hf : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ f y) :
    ∃! a : HolOs x, a.rep =ᶠ[𝓝[{y | q y ≠ 0}] x] f := by
  obtain ⟨a, ha⟩ := h.exists_holOs_extension hq h0 hd hf
  refine ⟨a, ha, ?_⟩
  intro b hb
  apply holOs_extension_unique hq hd
  exact hb.trans ha.symm

/-- The actual extension operator. No value of `f` on `q = 0` enters its specification. -/
def Slow.holOsExtension
    (h : Slow (𝓝[{y | q y ≠ 0}] x) (norm ∘ q) (norm ∘ f))
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) (hd : fderiv ℂ q x ≠ 0)
    (hf : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ f y) : HolOs x :=
  (h.exists_holOs_extension hq h0 hd hf).choose

theorem Slow.holOsExtension_spec
    (h : Slow (𝓝[{y | q y ≠ 0}] x) (norm ∘ q) (norm ∘ f))
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0) (hd : fderiv ℂ q x ≠ 0)
    (hf : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ f y) :
    (h.holOsExtension hq h0 hd hf).rep =ᶠ[𝓝[{y | q y ≠ 0}] x] f :=
  (h.exists_holOs_extension hq h0 hd hf).choose_spec

/-- Along an analytic disc not contained in the boundary germ, the local equation
has finite positive order. In particular tangency is allowed. -/
theorem curve_power_lower_bound {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (h0 : u 0 = 0)
    (hne : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), u t = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 (0 : ℂ), c * ‖t‖ ^ N ≤ ‖u t‖ := by
  obtain ⟨N, g, hg, hgn, he⟩ := hu.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have hN : 0 < N := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hgn (by simpa [h0] using he.self_of_nhds.symm)
  have hp := norm_pos_iff.mpr hgn
  refine ⟨N, hN, ‖g 0‖ / 2, half_pos hp, ?_⟩
  filter_upwards [he, hg.continuousAt.tendsto.norm.eventually_const_lt (half_lt_self hp)]
    with t ht hb
  rw [ht, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left hb.le (by positivity)

/-- Restriction to a sufficiently small disc, using `Slow.removable` rather than
joint removal. Only the disc must avoid being contained in the divisor; no
smoothness of the divisor is needed for this one-dimensional assertion. -/
theorem Slow.removable_on_analytic_disc {γ : ℂ → E}
    (h : Slow (𝓝[{y | q y ≠ 0}] x) (norm ∘ q) (norm ∘ f))
    (hq : AnalyticAt ℂ q x) (h0 : q x = 0)
    (hf : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ f y)
    (hγ : AnalyticAt ℂ γ 0) (hx : γ 0 = x)
    (hne : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), q (γ t) = 0) :
    ∃ R : ℝ, 0 < R ∧ AnalyticOnNhd ℂ (Function.update (f ∘ γ) 0
      (limUnder (𝓝[≠] (0 : ℂ)) (f ∘ γ))) (Metric.ball (0 : ℂ) R) := by
  have hu := hq.comp_of_eq hγ hx
  obtain ⟨N, hN, c, hc, hl⟩ := curve_power_lower_bound hu (by simp [hx, h0]) hne
  have ht : Tendsto γ (𝓝[≠] (0 : ℂ)) (𝓝[{y | q y ≠ 0}] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hu.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne⟩
    rw [← hx]
    exact hγ.continuousAt.continuousWithinAt
  have hs := h.along_punctured_curve ht hc hN (hl.filter_mono nhdsWithin_le_nhds)
  have ha := hγ.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp (ht.eventually hf))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp ha
  exact ⟨R, hR, removable_along_chart hs hR (fun t ht => (hball ht.1).1)
    (fun t ht => (hball ht.1).2 ht.2)⟩

/-- The same limit holds along *all* approaches with vanishing radius, not just
on individual discs. The bound used for δ comes from the estimate at δ / 2. -/
theorem Slow.tendsto_weighted_zero {T : Type*} {l : Filter T} {r d : T → ℝ}
    (h : Slow l r d) (hr : Tendsto r l (𝓝 0)) (hp : ∀ᶠ t in l, 0 < r t)
    (hd : ∀ᶠ t in l, 0 ≤ d t) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => r t ^ δ * d t) l (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := h (δ / 2) (half_pos hδ)
  have ht := (hr.rpow_const_nhds_zero (half_pos hδ)).const_mul C
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hp, hd] with t ht ht'
    exact mul_nonneg (Real.rpow_nonneg ht.le _) ht'
  · filter_upwards [hp, hb] with t ht ht'
    refine (mul_le_mul_of_nonneg_left ht' (Real.rpow_nonneg ht.le δ)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add ht, show δ + -(δ / 2) = δ / 2 by ring]

section Chart
variable {X : Type*} [TopologicalSpace X] [Plots X]
  {φ : E → X} {a F : X → ℂ}

/-- Transport through an actual local biholomorphism. The conclusion lives on
`X`, not in the chosen coordinate space. Holomorphicity is only required where
`a` is nonzero. -/
theorem Slow.existsUnique_holOs_in_chart (hφ : HolIsoAt φ x)
    (ha : HolAt a (φ x)) (h0 : a (φ x) = 0) (hd : fderiv ℂ (a ∘ φ) x ≠ 0)
    (h : Slow (𝓝[{y | a y ≠ 0}] (φ x)) (norm ∘ a) (norm ∘ F))
    (hf : ∀ᶠ y in 𝓝[{y | a y ≠ 0}] (φ x), HolAt F y) :
    ∃! b : HolOs (φ x), b.rep =ᶠ[𝓝[{y | a y ≠ 0}] (φ x)] F := by
  have hq : AnalyticAt ℂ (a ∘ φ) x := holAt_iff.mp (ha.comp hφ.holAt)
  have ht : Tendsto φ (𝓝[{z | (a ∘ φ) z ≠ 0}] x) (𝓝[{y | a y ≠ 0}] (φ x)) :=
    hφ.holAt.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun _ hz => hz
  have hs : Slow (𝓝[{z | (a ∘ φ) z ≠ 0}] x) (norm ∘ (a ∘ φ)) (norm ∘ (F ∘ φ)) := by
    intro ε hε
    obtain ⟨C, hC, hb⟩ := h ε hε
    exact ⟨C, hC, ht.eventually hb⟩
  have hF : ∀ᶠ z in 𝓝[{z | (a ∘ φ) z ≠ 0}] x, AnalyticAt ℂ (F ∘ φ) z := by
    filter_upwards [ht.eventually hf, hφ.holAt.eventually.filter_mono nhdsWithin_le_nhds]
      with z hz hφz
    exact holAt_iff.mp (hz.comp hφz)
  obtain ⟨b, hb⟩ := hs.exists_holOs_extension hq h0 hd hF
  obtain ⟨ψ, hψ, hl, _⟩ := hφ.exists_inverse
  have hψx : ψ (φ x) = x := hl.self_of_nhds
  let c := HolOs.pull' ψ hψ hψx b
  have hrep : c.rep ∘ φ =ᶠ[𝓝 x] b.rep := by
    have hu : c.rep ∘ φ =ᶠ[𝓝 x] (b.rep ∘ ψ) ∘ φ :=
      hφ.holAt.continuousAt.tendsto.eventually (HolOs.rep_pull' ψ hψ hψx b)
    exact hu.trans (hl.fun_comp b.rep)
  refine ⟨c, ?_, ?_⟩
  · change ∀ᶠ y in 𝓝[{y | a y ≠ 0}] (φ x), c.rep y = F y
    rw [eventually_nhdsWithin_iff, ← hφ.map_nhds_eq, eventually_map]
    exact eventually_nhdsWithin_iff.mp ((hrep.filter_mono nhdsWithin_le_nhds).trans hb)
  · intro d hd'
    have hdrep := HolOs.rep_pull φ hφ.holAt d
    have heq : HolOs.pull φ hφ.holAt d = b := by
      apply holOs_extension_unique hq hd
      have hdF : d.rep ∘ φ =ᶠ[𝓝[{z | (a ∘ φ) z ≠ 0}] x] F ∘ φ := ht.eventually hd'
      exact (hdrep.filter_mono nhdsWithin_le_nhds).trans (hdF.trans hb.symm)
    apply HolOs.ext_rep
    rw [← hφ.map_nhds_eq, Filter.EventuallyEq, eventually_map]
    rw [heq] at hdrep
    exact hdrep.symm.trans hrep.symm

end Chart

section OffOnGerms
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Vojta.Geometry
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4800

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {f : OffOn D U → ℂ}

/-- The complex-valued equation, before taking the norm in `Equation.radius`. -/
def Equation.evalFn (a : Equation D y) (p : Y.ratPt) : ℂ := p.val.eval a.a

theorem Equation.holAt_evalFn (a : Equation D y) : HolAt a.evalFn y :=
  a.regular.holAt_eval.comp regAt_subtype_val

/-- The zero set of the chosen *algebraic* equation agrees locally with the
specified boundary. This uses both implications, including at the centre. -/
theorem Equation.eventually_off_iff (a : Equation D y) (hD : IsClosed D) :
    ∀ᶠ p in 𝓝 y, p.val.support ∉ D ↔ a.evalFn p ≠ 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have he := ((boundaryIdeal D).fg.fgAt y.val.support).eventually_eq
    (fgAt_span_singleton a.regular) a.gen
  have ht : Tendsto (fun p : Y.ratPt => p.val.support) (𝓝 y) (𝓝 y.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto y
  filter_upwards [ht.eventually he] with p hp
  rw [Equation.evalFn, p.val.eval_ne_zero_iff, ← mem_support_boundaryIdeal hD,
    mem_support_iff_stalk_ne_top, hp, not_not, Ideal.span_singleton_eq_top]

theorem Equation.evalFn_zero (a : Equation D y) (hD : IsClosed D) (hy : y.val.support ∈ D) :
    a.evalFn y = 0 := by
  by_contra hn
  exact ((a.eventually_off_iff hD).self_of_nhds.mpr hn) hy

/-- The map out of the actual punctured open covers the full nonzero germ. -/
theorem Equation.map_punctOn (a : Equation D y) (hD : IsClosed D) (hU : U ∈ 𝓝 y) :
    map (fun p : OffOn D U => p.val.val) (punctOn D y U) = 𝓝[{z | a.evalFn z ≠ 0}] y := by
  have hr : Set.range (fun p : OffOn D U => p.val.val) ∈ away D y := by
    have hm : ∀ᶠ z in away D y, z ∈ U := nhdsWithin_le_nhds hU
    have hn : ∀ᶠ z in away D y, z.val.support ∉ D := self_mem_nhdsWithin
    filter_upwards [hm, hn] with z hz hnz
    exact ⟨⟨⟨z, hnz⟩, hz⟩, rfl⟩
  rw [punctOn, punct, comap_comap]
  refine (map_comap_of_mem hr).trans ?_
  exact nhdsWithin_eq_iff_eventuallyEqSet.mpr ((a.eventually_off_iff hD).mono
    fun _ hp => propext hp)

/-- An arbitrary ambient representative. No claim of continuity (let alone
holomorphy) is made on the boundary or outside the open. -/
def OffOn.scalarRep (f : OffOn D U → ℂ) (z : Y.ratPt) : ℂ := by
  classical
  exact if h : z.val.support ∉ D ∧ z ∈ U then f ⟨⟨z, h.1⟩, h.2⟩ else 0

@[simp] theorem OffOn.scalarRep_apply (f : OffOn D U → ℂ) (p : OffOn D U) :
    OffOn.scalarRep f p.val.val = f p := by
  simp [OffOn.scalarRep, p.property, p.val.property]

/-- The representative is holomorphic on the open complement by the subtype
plot structure; the locally defined lift is the identity after projection. -/
theorem OffOn.holAt_scalarRep (hD : IsClosed D) (hU : IsOpen U)
    (hf : ∀ p, HolAt f p) (p : OffOn D U) : HolAt (OffOn.scalarRep f) p.val.val := by
  classical
  let r (z : Y.ratPt) : OffOn D U :=
    if h : z.val.support ∉ D ∧ z ∈ U then ⟨⟨z, h.1⟩, h.2⟩ else p
  have hmem : ∀ᶠ z in 𝓝 p.val.val, z.val.support ∉ D ∧ z ∈ U := by
    have ht : Continuous (fun z : Y.ratPt => z.val.support) :=
      Scheme.pt.continuous_support.comp continuous_subtype_val
    exact ((hD.isOpen_compl.preimage ht).eventually_mem p.val.property).and
      (hU.eventually_mem p.property)
  have he : id =ᶠ[𝓝 p.val.val] fun z => (r z).val.val := by
    filter_upwards [hmem] with z hz
    simp [r, hz]
  have hr : HolAt r p.val.val := regAt_subtype.mpr (regAt_subtype.mpr (regAt_id.congr he))
  apply ((hf _).comp hr).congr
  filter_upwards [he] with z hz
  exact (OffOn.scalarRep_apply f (r z)).symm.trans (congrArg (OffOn.scalarRep f) hz.symm)

/-- Convert a scalar section on `OffOn` into holomorphic and growth data only
on the nonzero germ. The same bridge works with and without boundary smoothness. -/
theorem Slow.offOn_scalar_data (a : Equation D y) (hD : IsClosed D) (hU : IsOpen U)
    (hy : y ∈ U) (hf : ∀ p, HolAt f p)
    (h : Slow (punctOn D y U) (fun p => a.radius p.val.val) (norm ∘ f)) :
    Slow (𝓝[{z | a.evalFn z ≠ 0}] y) (norm ∘ a.evalFn) (norm ∘ OffOn.scalarRep f) ∧
    ∀ᶠ z in 𝓝[{z | a.evalFn z ≠ 0}] y, HolAt (OffOn.scalarRep f) z := by
  rw [← a.map_punctOn hD (hU.mem_nhds hy)]
  constructor
  · intro ε hε
    obtain ⟨C, hC, hb⟩ := h ε hε
    refine ⟨C, hC, eventually_map.mpr ?_⟩
    filter_upwards [hb] with p hp
    simp only [Function.comp_apply, OffOn.scalarRep_apply]
    exact hp
  · exact eventually_map.mpr (Eventually.of_forall (OffOn.holAt_scalarRep hD hU hf))

/-- Joint zero-weight asymptotics on the actual punctured neighbourhood. The
parameters tangential to the divisor may vary arbitrarily as the radius shrinks. -/
theorem Slow.offOn_weighted_zero (a : Equation D y) (hD : IsClosed D)
    (hDy : y.val.support ∈ D)
    (h : Slow (punctOn D y U) (fun p => a.radius p.val.val) (norm ∘ f))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun p => a.radius p.val.val ^ δ * ‖f p‖) (punctOn D y U) (𝓝 0) := by
  have ht := (punct_val D y).comp (punctOn_val D y U)
  have hr : Tendsto (fun p => a.radius p.val.val) (punctOn D y U) (𝓝 0) := by
    have he := a.holAt_evalFn.continuousAt.tendsto.norm.comp (ht.mono_right nhdsWithin_le_nhds)
    rw [a.evalFn_zero hD hDy, norm_zero] at he
    exact he
  exact h.tendsto_weighted_zero hr (ht.eventually (a.pos hD))
    (.of_forall fun p => norm_nonneg _) hδ

/-- A fixed patch for each weight: after choosing `W`, the normal radius `ρ`
works simultaneously for every tangential parameter in `W`. In particular
`W` does not depend on `ε` or a choice of transverse disc. This is a direct
consequence of growth, before constructing any extension. -/
theorem Slow.offOn_uniform_normal (a : Equation D y) (hD : IsClosed D)
    (hU : IsOpen U) (hy : y ∈ U)
    (h : Slow (punctOn D y U) (fun p => a.radius p.val.val) (norm ∘ f))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set Y.ratPt, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : OffOn D U,
        p.val.val ∈ W → a.radius p.val.val < ρ → a.radius p.val.val ^ δ * ‖f p‖ < ε := by
  obtain ⟨C, _, hb⟩ := h (δ / 2) (half_pos hδ)
  have hb' : ∀ᶠ z in 𝓝[{z | a.evalFn z ≠ 0}] y,
      ‖OffOn.scalarRep f z‖ ≤ C * a.radius z ^ (-(δ / 2)) := by
    rw [← a.map_punctOn hD (hU.mem_nhds hy), eventually_map]
    simp only [OffOn.scalarRep_apply]
    exact hb
  obtain ⟨W, hW, ho, hyW⟩ := mem_nhds_iff.mp ((hU.eventually_mem hy).and
    ((a.eventually_off_iff hD).and (eventually_nhdsWithin_iff.mp hb')))
  refine ⟨W, ho, hyW, fun _ hz => (hW hz).1, ?_⟩
  intro ε hε
  have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  have hlim := (ht.rpow_const_nhds_zero (half_pos hδ)).const_mul C
  rw [mul_zero] at hlim
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.mem_nhds_iff.mp (hlim.eventually_lt_const hε)
  refine ⟨ρ, hρ, ?_⟩
  intro p hp hr
  have hn := (hW hp).2.1.mp p.val.property
  have hpos : 0 < a.radius p.val.val := norm_pos_iff.mpr hn
  have hbound := (hW hp).2.2 hn
  rw [OffOn.scalarRep_apply] at hbound
  have hm : a.radius p.val.val ∈ Metric.ball (0 : ℝ) ρ := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
  refine lt_of_le_of_lt ?_ (hsmall hm)
  refine (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hpos.le δ)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hpos, show δ + -(δ / 2) = δ / 2 by ring]

variable {φ : E → Y.ratPt}

/-- Extension from an actual `OffOn` section, in a smooth chart of any finite
complex dimension. The derivative condition is on the local equation, not the
section. No values of the section on `D` are inputs. -/
theorem Slow.existsUnique_offOn_holOs (a : Equation D y) (hD : IsClosed D) (hU : IsOpen U)
    (hy : y ∈ U) (hDy : y.val.support ∈ D) (hφ : HolIsoAt φ x) (hx : φ x = y)
    (hd : fderiv ℂ (a.evalFn ∘ φ) x ≠ 0) (hf : ∀ p, HolAt f p)
    (h : Slow (punctOn D y U) (fun p => a.radius p.val.val) (norm ∘ f)) :
    ∃! b : HolOs y, ∀ᶠ p in punctOn D y U, b.rep p.val.val = f p := by
  subst y
  obtain ⟨hs, hF⟩ := h.offOn_scalar_data a hD hU hy hf
  have he := hs.existsUnique_holOs_in_chart hφ a.holAt_evalFn (a.evalFn_zero hD hDy) hd hF
  have heq (b : HolOs (φ x)) :
      (b.rep =ᶠ[𝓝[{z | a.evalFn z ≠ 0}] (φ x)] OffOn.scalarRep f) ↔
        ∀ᶠ p in punctOn D (φ x) U, b.rep p.val.val = f p := by
    rw [← a.map_punctOn hD (hU.mem_nhds hy), Filter.EventuallyEq, eventually_map]
    simp only [OffOn.scalarRep_apply]
  obtain ⟨b, hb, hu⟩ := he
  exact ⟨b, (heq b).mp hb, fun c hc => hu c ((heq c).mpr hc)⟩

/-- Scalar zero-weight extension, with values in the local analytic ring of the
original space, not just the local ring of a coordinate domain. -/
def Slow.offOnHolOs (a : Equation D y) (hD : IsClosed D) (hU : IsOpen U)
    (hy : y ∈ U) (hDy : y.val.support ∈ D) (hφ : HolIsoAt φ x) (hx : φ x = y)
    (hd : fderiv ℂ (a.evalFn ∘ φ) x ≠ 0) (hf : ∀ p, HolAt f p)
    (h : Slow (punctOn D y U) (fun p => a.radius p.val.val) (norm ∘ f)) : HolOs y :=
  (h.existsUnique_offOn_holOs a hD hU hy hDy hφ hx hd hf).exists.choose

theorem Slow.offOnHolOs_spec (a : Equation D y) (hD : IsClosed D) (hU : IsOpen U)
    (hy : y ∈ U) (hDy : y.val.support ∈ D) (hφ : HolIsoAt φ x) (hx : φ x = y)
    (hd : fderiv ℂ (a.evalFn ∘ φ) x ≠ 0) (hf : ∀ p, HolAt f p)
    (h : Slow (punctOn D y U) (fun p => a.radius p.val.val) (norm ∘ f)) :
    ∀ᶠ p in punctOn D y U, (h.offOnHolOs a hD hU hy hDy hφ hx hd hf).rep p.val.val = f p :=
  (h.existsUnique_offOn_holOs a hD hU hy hDy hφ hx hd hf).exists.choose_spec

/-- This characterization also proves independence of the chart and of the
chosen regular equation: neither occurs in the condition on `b`. -/
theorem Slow.eq_offOnHolOs_iff (a : Equation D y) (hD : IsClosed D) (hU : IsOpen U)
    (hy : y ∈ U) (hDy : y.val.support ∈ D) (hφ : HolIsoAt φ x) (hx : φ x = y)
    (hd : fderiv ℂ (a.evalFn ∘ φ) x ≠ 0) (hf : ∀ p, HolAt f p)
    (h : Slow (punctOn D y U) (fun p => a.radius p.val.val) (norm ∘ f)) (b : HolOs y) :
    b = h.offOnHolOs a hD hU hy hDy hφ hx hd hf ↔
      ∀ᶠ p in punctOn D y U, b.rep p.val.val = f p := by
  have he := h.offOnHolOs_spec a hD hU hy hDy hφ hx hd hf
  exact ⟨fun hb => hb.symm ▸ he, fun hb =>
    (h.existsUnique_offOn_holOs a hD hU hy hDy hφ hx hd hf).unique hb he⟩

/-- The one-variable argument on the original space. On a sufficiently small
punctured disc every image point actually belongs to `OffOn D U`, and the
updated function equals the section there. Finite contact order is deduced,
not assumed. No smoothness of the boundary is required for this restriction. -/
theorem Slow.offOn_removable_disc {γ : ℂ → Y.ratPt}
    (a : Equation D y) (hD : IsClosed D) (hU : IsOpen U)
    (hy : y ∈ U) (hDy : y.val.support ∈ D) (hf : ∀ p, HolAt f p)
    (h : Slow (punctOn D y U) (fun p => a.radius p.val.val) (norm ∘ f))
    (hγ : HolAt γ 0) (hx : γ 0 = y)
    (hne : ∃ᶠ t in 𝓝 (0 : ℂ), (γ t).val.support ∉ D) :
    let F := OffOn.scalarRep f ∘ γ
    let G := Function.update F 0 (limUnder (𝓝[≠] (0 : ℂ)) F)
    ∃ R : ℝ, 0 < R ∧ AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) R) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) R \ {0}, ∃ p : OffOn D U, p.val.val = γ t ∧ G t = f p := by
  subst y
  obtain ⟨hs, hF⟩ := h.offOn_scalar_data a hD hU hy hf
  let u := a.evalFn ∘ γ
  have hu : AnalyticAt ℂ u 0 := holAt_iff.mp (a.holAt_evalFn.comp hγ)
  have h0 : u 0 = 0 := a.evalFn_zero hD hDy
  have hmem := hγ.continuousAt.tendsto.eventually (a.eventually_off_iff hD)
  have hn : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), u t = 0 := by
    intro hz
    obtain ⟨t, ht, hiff, he⟩ := (hne.and_eventually (hmem.and hz)).exists
    exact (hiff.mp ht) he
  have ht : Tendsto γ (𝓝[{t | u t ≠ 0}] 0) (𝓝[{z | a.evalFn z ≠ 0}] (γ 0)) :=
    hγ.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun _ hz => hz
  have hc : Slow (𝓝[{t | u t ≠ 0}] 0) (norm ∘ u) (norm ∘ (OffOn.scalarRep f ∘ γ)) := by
    intro ε hε
    obtain ⟨C, hC, hb⟩ := hs ε hε
    exact ⟨C, hC, ht.eventually hb⟩
  have hreg : ∀ᶠ t in 𝓝[{t | u t ≠ 0}] 0, AnalyticAt ℂ (OffOn.scalarRep f ∘ γ) t := by
    filter_upwards [ht.eventually hF, hγ.eventually.filter_mono nhdsWithin_le_nhds]
      with t hFt hγt
    exact holAt_iff.mp (hFt.comp hγt)
  obtain ⟨R, hR, hG⟩ := hc.removable_on_analytic_disc hu h0 hreg (γ := id) analyticAt_id rfl hn
  have he : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → (γ t).val.support ∉ D ∧ γ t ∈ U := by
    have hne' := hu.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
    filter_upwards [hmem, hγ.continuousAt.tendsto.eventually (hU.eventually_mem hy),
      eventually_nhdsWithin_iff.mp hne'] with t hiff hUt hut ht0
    exact ⟨hiff.mpr (hut ht0), hUt⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min R r, lt_min hR hr, hG.mono (Metric.ball_subset_ball (min_le_left _ _)), ?_⟩
  intro t ht
  have hm := hball (Metric.ball_subset_ball (min_le_right R r) ht.1) ht.2
  let p : OffOn D U := ⟨⟨γ t, hm.1⟩, hm.2⟩
  refine ⟨p, rfl, ?_⟩
  rw [Function.update_of_ne (show t ≠ 0 from ht.2)]
  exact OffOn.scalarRep_apply f p

end OffOnGerms

#print axioms Slow.offOn_removable_disc
#print axioms Slow.offOn_weighted_zero
#print axioms Slow.offOn_uniform_normal
#print axioms Slow.existsUnique_offOn_holOs
#print axioms Slow.offOnHolOs_spec
#print axioms Slow.eq_offOnHolOs_iff
#print axioms Slow.offOn_scalar_data
#print axioms Slow.tendsto_weighted_zero
#print axioms Slow.existsUnique_holOs_in_chart
#print axioms Slow.removable_on_analytic_disc
#print axioms Slow.holOsExtension_spec
#print axioms Slow.existsUnique_holOs_extension
#print axioms holOs_extension_unique_of_shrink
end Positive.Active.Deng
end
