import DengMarkedBlocks
import DengTensorMetric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Truncating singular determinant weights

The Gram weight is only prescribed on the good open set. At its poles
we use generators on a *neighbourhood* of the bad set, not sections on
the whole compactification. A convex smooth maximum joins the two metrics
across a compact collar. The curvature sign is checked by lower support
on complex lines, including in the transition region. A single positive
power generated near the boundary suffices; a simultaneous Kodaira twist
handles the fixed cost of the boundary. On a curve even this local
generation is automatic. For the marked determinant the weight is built
from pointwise matrix transitions; only the diagonal entries are estimated.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open scoped ComplexConjugate ContDiff
namespace Positive.Active.Deng.SatSingular
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open SatPositive Kahler
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

section Max
open MeasureTheory Real

/-- A convex primitive which vanishes on `(-∞,0]` and is affine with
slope one on `[1,∞)`. The intercept is irrelevant for metrics. -/
def ramp (a : ℝ) : ℝ := ∫ t in (0 : ℝ)..a, smoothTransition t

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  have h := smoothTransition.continuous
  have hd (a : ℝ) : HasDerivAt ramp (smoothTransition a) a :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun a ↦ (hd a).differentiableAt, (funext fun a ↦ (hd a).deriv).symm ▸
    (smoothTransition.contDiff : ContDiff ℝ ∞ smoothTransition)⟩

theorem ramp_zero {a : ℝ} (ha : a ≤ 0) : ramp a = 0 := by
  have he : Set.EqOn smoothTransition (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 a) := by
    rw [Set.uIcc_of_ge ha]
    exact fun _ h ↦ smoothTransition.zero_of_nonpos h.2
  rw [ramp, intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_zero]

theorem ramp_top {a : ℝ} (ha : 1 ≤ a) : ramp a = ramp 1 + (a - 1) := by
  have he : Set.EqOn smoothTransition (fun _ ↦ (1 : ℝ)) (Set.uIcc 1 a) := by
    rw [Set.uIcc_of_le ha]
    exact fun _ h ↦ smoothTransition.one_of_one_le h.1
  have h := smoothTransition.continuous
  unfold ramp
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 1)
    (h.intervalIntegrable 1 a), intervalIntegral.integral_congr he,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

theorem ramp_support (a b : ℝ) : ramp a + smoothTransition a * (b-a) ≤ ramp b := by
  have h := smoothTransition.continuous
  have hc : Continuous (fun _ : ℝ ↦ smoothTransition a) := continuous_const
  unfold ramp
  rcases le_total a b with hab|hba
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hab
      (hc.intervalIntegrable _ _) (h.intervalIntegrable _ _)
      (fun _ hx ↦ smoothTransition.monotone hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hi
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 a)
      (h.intervalIntegrable a b)]
    exact add_le_add_right hi _
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hba
      (h.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      (fun _ hx ↦ smoothTransition.monotone hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 b)
      (h.intervalIntegrable b a)]
    linarith
end Max

/-- A lower contact test; the test function need not itself be smooth. -/
def Contact (f : ℂ → ℝ) : Prop :=
  ∃ (g : ℂ → ℝ) (b : ℝ), 0 ≤ b ∧ Tendsto (leviQuotient g) (𝓝[≠] 0) (𝓝 b) ∧
    g 0 = f 0 ∧ ∀ᶠ t in 𝓝 0, g t ≤ f t

namespace Contact
variable {f g : ℂ → ℝ}

theorem of_limit {b : ℝ} (hb : 0 ≤ b) (h : Tendsto (leviQuotient f) (𝓝[≠] 0) (𝓝 b)) :
    Contact f := ⟨f,b,hb,h,rfl,Eventually.of_forall fun _ ↦ le_rfl⟩

theorem mono (h : Contact f) (h₀ : f 0 = g 0) (hle : ∀ᶠ t in 𝓝 0, f t ≤ g t) : Contact g := by
  obtain ⟨u,b,hb,hl,hu,he⟩ := h
  exact ⟨u,b,hb,hl,hu.trans h₀,(he.and hle).mono fun _ hh ↦ hh.1.trans hh.2⟩

theorem congr (h : Contact f) (he : f =ᶠ[𝓝 0] g) : Contact g :=
  h.mono he.self_of_nhds (he.mono fun _ h ↦ le_of_eq h)

theorem const (c : ℝ) : Contact (fun _ ↦ c) := by
  apply of_limit (b := 0) le_rfl
  exact tendsto_const_nhds.congr fun _ ↦ by unfold leviQuotient; ring

theorem add (hf : Contact f) (hg : Contact g) : Contact (fun t ↦ f t + g t) := by
  obtain ⟨u,a,ha,hu,h₁,he⟩ := hf
  obtain ⟨w,b,hb,hw,h₂,hd⟩ := hg
  exact ⟨fun t ↦ u t + w t, a+b, add_nonneg ha hb,
    (hu.add hw).congr fun t ↦ by unfold leviQuotient; ring, by simp only [h₁,h₂],
    (he.and hd).mono fun _ h ↦ add_le_add h.1 h.2⟩

theorem scale (hf : Contact f) {c : ℝ} (hc : 0 ≤ c) : Contact (fun t ↦ c * f t) := by
  obtain ⟨u,a,ha,hu,h₁,he⟩ := hf
  exact ⟨fun t ↦ c * u t, c*a, mul_nonneg hc ha,
    (hu.const_mul c).congr fun t ↦ by unfold leviQuotient; ring, by simp only [h₁],
    he.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hc⟩

/-- Positivity survives the entire transition, not only the two plateaux. -/
theorem join (hf : Contact f) (hg : Contact g) :
    Contact (fun t ↦ g t + ramp (f t - g t)) := by
  let a := f 0 - g 0
  let s := Real.smoothTransition a
  have hs : 0 ≤ s := Real.smoothTransition.nonneg a
  have ht : 0 ≤ 1-s := sub_nonneg.mpr (Real.smoothTransition.le_one a)
  refine (((hf.scale hs).add (hg.scale ht)).add (const (ramp a - s * a))).mono ?_ ?_
  · dsimp only [a]; ring
  · exact Eventually.of_forall fun t ↦ by
      have h : ramp a + s * ((f t - g t) - a) ≤ ramp (f t - g t) := ramp_support _ _
      linarith

theorem lns_of_unit {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0) :
    Contact (fun t ↦ lns (u t)) := by
  have ha : AnalyticAt ℂ (fun t ↦ u t / u 0) 0 := hu.div analyticAt_const hn
  have hl := ha.clog (by rw [div_self hn]; exact Complex.one_mem_slitPlane)
  have hc := (of_limit le_rfl (leviQuotient_re hl)).scale (show (0 : ℝ) ≤ 2 by norm_num)
  apply (hc.add (const (lns (u 0)))).congr
  filter_upwards [hu.continuousAt.eventually_ne hn] with t ht
  have he := lns_mul (div_ne_zero ht hn) hn
  rw [div_mul_cancel₀ _ hn] at he
  rw [he,Complex.log_re,lns,lns,Real.log_pow,Real.log_pow]
  norm_num
end Contact

section Curvature
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℝ} {x : E}

/-- Unlike the equality for Gram weights, only a lower test for the
four-point quotient is needed here. Use real radii to see the Hessian. -/
theorem trace_contact (hf : ContDiffAt ℝ 2 f x) (v : E)
    (hc : Contact (fun t : ℂ ↦ f (x + t • v))) :
    0 ≤ (fderiv ℝ (fderiv ℝ f) x v v +
      fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • v)) / 4 := by
  obtain ⟨g,b,hb,hl,he,hg⟩ := hc
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
  have hd := ((centralDifference_limit hf v).add
    (centralDifference_limit hf (Complex.I • v))).div_const 4
  have hr : Tendsto (fun t : ℝ ↦ leviQuotient (fun s : ℂ ↦ f (x + s • v)) t)
      (𝓝[≠] 0) _ := hd.congr fun t ↦ by
    simp only [leviQuotient, Complex.norm_real, Real.norm_eq_abs, sq_abs, zero_smul, add_zero,
      neg_smul, mul_smul, Complex.coe_smul, smul_comm Complex.I t]
    ring
  refine hb.trans (le_of_tendsto_of_tendsto (hl.comp ht) hr ?_)
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hi := ht'.const_mul Complex.I
  rw [mul_zero] at hi
  have hm := ht'.neg
  have hn := hi.neg
  rw [neg_zero] at hm hn
  filter_upwards [ht'.eventually hg, hm.eventually hg, hi.eventually hg, hn.eventually hg]
    with t h₁ h₂ h₃ h₄
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sub_le_sub (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄))
      (le_of_eq (congrArg (fun y : ℝ ↦ 4*y) he.symm))) (sq_nonneg _)) (by norm_num)

-- Local Wirtinger computation, as in HiggsPluckerFrame.lean (private there).
private theorem deriv_minus_real (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun z ↦ Wirtinger.minus (fderiv ℝ (fun t ↦ (f t : ℂ)) z) w) x v =
      (2 : ℂ)⁻¹ * (↑(fderiv ℝ (fderiv ℝ f) x v w) + Complex.I *
        ↑(fderiv ℝ (fderiv ℝ f) x v (Complex.I • w))) := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let k (b : E) := fun z ↦ (fderiv ℝ f z b : ℂ)
  have dk (b : E) : HasFDerivAt (k b) (Complex.ofRealCLM.comp (H.flip b)) x := by
    have d := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have c := d.clm_apply (hasFDerivAt_const b x (𝕜 := ℝ))
    rw [ContinuousLinearMap.comp_zero,zero_add] at c
    exact Complex.ofRealCLM.hasFDerivAt.comp x c
  have he : (fun z ↦ Wirtinger.minus (fderiv ℝ (fun t ↦ (f t : ℂ)) z) w) =ᶠ[𝓝 x]
      fun z ↦ (2 : ℂ)⁻¹ * (k w z + Complex.I * k (Complex.I • w) z) := by
    filter_upwards [hf.eventually (by simp)] with z hz
    have hz' := Complex.ofRealCLM.hasFDerivAt.comp z (hz.differentiableAt (by norm_num)).hasFDerivAt
    change Wirtinger.minus (fderiv ℝ (Complex.ofRealCLM ∘ f) z) w = _
    rw [hz'.fderiv, Wirtinger.minus_apply]
    rfl
  have d := ((dk w).add ((dk (Complex.I • w)).const_mul Complex.I)).const_mul ((2 : ℂ)⁻¹)
  simp only [Pi.add_apply] at d
  rw [he.fderiv_eq, d.fderiv]
  rfl

theorem chern_contact (hf : ContDiffAt ℝ 2 f x) (v : E)
    (hc : Contact (fun t : ℂ ↦ f (x + t • v))) :
    0 ≤ (chernEval (fun z ↦ (f z : ℂ)) x v (Complex.I • v)).re := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hh : chernEval (fun z ↦ (f z : ℂ)) x v (Complex.I • v) =
      ↑((fderiv ℝ (fderiv ℝ f) x v v +
        fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • v)) / 4 / Real.pi) := by
    rw [chernEval, deriv_minus_real hf, deriv_minus_real hf, hs v (Complex.I • v), smul_smul,
      Complex.I_mul_I, neg_one_smul, map_neg]
    push_cast
    rw [show (Complex.I / (2 * Real.pi : ℂ)) = Complex.I * (2 * Real.pi : ℂ)⁻¹ by ring]
    generalize fderiv ℝ (fderiv ℝ f) x = H
    field_simp [Real.pi_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hh,Complex.ofReal_re]
  exact div_nonneg (trace_contact hf v hc) Real.pi_pos.le
end Curvature

section Local
variable {Y : Type} [TopologicalSpace Y] [Plots Y]
    {L : Frames Y} {φ ψ : Y → ℝ} {x : Y}

/-- Auxiliary property of a metric germ in all local frames. Only used
inside the construction; proved from columns / generators below. -/
def Good (L : Frames Y) (φ : Y → ℝ) (x : Y) : Prop :=
  ∀ f, L.frame f x → SmoothAt (fun y ↦ φ y - lns (f y)) x ∧
    ∀ (γ : ℂ → Y), HolAt γ 0 → γ 0 = x → Contact (fun t ↦ φ (γ t) - lns (f (γ t)))

namespace Good

theorem congr (h : Good L φ x) (he : φ =ᶠ[𝓝 x] ψ) : Good L ψ x := by
  intro f hf
  have e : (fun y ↦ φ y - lns (f y)) =ᶠ[𝓝 x] (fun y ↦ ψ y - lns (f y)) :=
    he.mono fun y hy ↦ by simp only [hy]
  refine ⟨((h f hf).1).congr e, fun γ hγ h₀ ↦ ((h f hf).2 γ hγ h₀).congr ?_⟩
  exact (hγ.continuousAt.tendsto.eventually (h₀.symm ▸ e))

theorem shift (h : Good L φ x) (a : ℝ) : Good L (fun y ↦ φ y + a) x := by
  intro f hf
  obtain ⟨hs,hc⟩ := h f hf
  constructor
  · exact (hs.add (regAt_const (c := a))).congr (Eventually.of_forall fun y ↦ by ring)
  · exact fun γ hγ h₀ ↦ ((hc γ hγ h₀).add (Contact.const a)).congr
      (Eventually.of_forall fun t ↦ by ring)

theorem join (h : Good L φ x) (k : Good L ψ x) :
    Good L (fun y ↦ ψ y + ramp (φ y - ψ y)) x := by
  intro f hf
  obtain ⟨ha,ca⟩ := h f hf
  obtain ⟨hb,cb⟩ := k f hf
  have hr (t : ℝ) : SmoothAt ramp t := smoothAt_iff.mpr
    (Eventually.of_forall fun _ ↦ ramp_smooth.contDiffAt)
  constructor
  · apply (hb.add ((hr _).comp (ha.sub hb))).congr
    exact Eventually.of_forall fun y ↦ by simp only [comp_apply,sub_sub_sub_cancel_right]; ring
  · intro γ hγ h₀
    apply ((ca γ hγ h₀).join (cb γ hγ h₀)).congr
    exact Eventually.of_forall fun t ↦ by simp only [sub_sub_sub_cancel_right]; ring

theorem diff (h : Good L φ x) (k : Good L ψ x) : ContinuousAt (fun y ↦ φ y - ψ y) x := by
  obtain ⟨f,hf⟩ := L.cover x
  simpa only [sub_sub_sub_cancel_right] using (((h f hf).1.sub (k f hf).1).continuousAt)
end Good

/-- The boundary can be arbitrary. A downward pole allows the comparison
level to be chosen *after* taking the minimum on the outer collar. -/
theorem truncate [T2Space Y] [CompactSpace Y] {U W : Set Y}
    (hu : IsOpen U) (hw : IsOpen W) (hcov : Uᶜ ⊆ W)
    (hφ : ∀ y ∈ U, Good L φ y) (hψ : ∀ y ∈ W, Good L ψ y)
    (hp : ∀ y ∉ U, Tendsto (fun z ↦ φ z - ψ z) (𝓝[U] y) atBot) :
    ∃ χ : Y → ℝ, (∀ y, Good L χ y) ∧ (∀ y ∉ W, χ y = φ y) ∧
      ∃ c : ℝ, ∀ y ∉ U, ∀ᶠ z in 𝓝 y, χ z = ψ z + c := by
  classical
  obtain ⟨V,hV,hi,hc⟩ := normal_exists_closure_subset hu.isClosed_compl hw hcov
  have hs : frontier V ⊆ U ∩ W := fun y hy ↦
    ⟨by by_contra hn; exact hy.2 (interior_maximal (Set.Subset.refl V) hV (hi hn)), hc hy.1⟩
  have hd : ContinuousOn (fun y ↦ φ y - ψ y) (frontier V) := fun y hy ↦
    ((hφ y (hs hy).1).diff (hψ y (hs hy).2)).continuousWithinAt
  obtain ⟨b,hb⟩ := isClosed_frontier.isCompact.bddBelow_image hd
  let a := b - 2
  let d := 1 - ramp 1
  let m := fun y ↦ (ψ y + a + ramp (φ y - (ψ y + a))) + d
  let χ := fun y ↦ if y ∈ V then (if y ∈ U then m y else ψ y + (a + d)) else φ y
  have pole (y) (hy : y ∉ U) : ∀ᶠ z in 𝓝 y, χ z = ψ z + (a + d) := by
    have hp' := eventually_nhdsWithin_iff.mp ((hp y hy).eventually (eventually_le_atBot a))
    filter_upwards [hV.mem_nhds (hi hy), hp'] with z hz he
    simp only [χ,ite_eq_left hz]
    split_ifs with hz'
    · have le : φ z - (ψ z + a) ≤ 0 := by linarith [he hz']
      simp only [m, ramp_zero le]; ring
    · rfl
  refine ⟨χ,?_,fun y hy ↦ ite_eq_right (fun hv ↦ hy (hc (subset_closure hv))), a+d, pole⟩
  intro y
  by_cases hy : y ∈ U
  · by_cases hv : y ∈ V
    · apply (((hφ y hy).join ((hψ y (hc (subset_closure hv))).shift a)).shift d).congr
      filter_upwards [hV.mem_nhds hv,hu.mem_nhds hy] with z hz hz'
      simp only [χ, ite_eq_left hz, ite_eq_left hz',m]
    · apply (hφ y hy).congr
      by_cases hcl : y ∈ closure V
      · have hf : y ∈ frontier V := ⟨hcl,fun hm ↦ hv (interior_subset hm)⟩
        have hlt : a + 1 < φ y - ψ y := by
          have hl : b ≤ φ y - ψ y := hb ⟨y,hf,rfl⟩
          dsimp [a]; linarith
        have hnear := ((hφ y hy).diff (hψ y (hc hcl))).eventually (lt_mem_nhds hlt)
        filter_upwards [hu.mem_nhds hy,hnear] with z hz he
        simp only [χ, ite_eq_left hz]
        split_ifs
        · have le : 1 ≤ φ z - (ψ z + a) := by change a + 1 < φ z - ψ z at he; linarith
          simp only [m,d,ramp_top le]; ring
        · rfl
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with z hz
        exact (ite_eq_right (fun h ↦ hz (subset_closure h))).symm
  · exact ((hψ y (hcov hy)).shift (a+d)).congr ((pole y hy).mono fun _ h ↦ h.symm)

variable [CManifold Y]
open Form in
/-- Construct the global form, with no metric or curvature witness in the
input. The `ddbar`s agree by holomorphic change of frame. -/
theorem metric_of_good (h : ∀ x, Good L φ x) :
    ∃ η, L.Represents φ η ∧ SmoothMetric.Semipositive η := by
  have hp (f) : ∃ u : Form Y (L.dom f), Potential φ f u := by
    have hs : SmoothOn (fun y ↦ (↑(φ y - lns (f y)) : ℂ)) (L.dom f) :=
      fun y hy ↦ (h y f hy).1.ofReal
    exact ⟨ofFun _ hs, hasDeg_ofFun _, fun _ hy ↦ value_ofFun hy⟩
  choose u hu using hp
  have agree (f g) x (_ : x ∈ (⊤ : TopologicalSpace.Opens Y))
      (hf : x ∈ L.dom f) (hg : x ∈ L.dom g) : (ddbar (u f)).EqAt (ddbar (u g)) x := by
    refine (restr_eq_restr inf_le_left inf_le_right).mp ?_ x ⟨hf,hg⟩
    have l : L.dom f ⊓ L.dom g ≤ L.dom f := inf_le_left
    obtain ⟨v,hv,eq⟩ := ((hu f).restrict l).change_frame (g := g)
      (fun _ h ↦ L.ne_zero h.1) (fun _ h ↦ L.ne_zero h.2) (fun _ h ↦ L.ratio h.1 h.2)
    rw [← ddbar_restr, ← ddbar_restr, ← eq, hv.unique ((hu g).restrict inf_le_right)]
  obtain ⟨η,hη⟩ := gluing (fun f ↦ ddbar (u f)) (fun x _ ↦ L.cover x) agree
  have eq (f) : ddbar (u f) = restr le_top η :=
    ((restr_eq_iff _).mpr (fun x ↦ hη f x trivial)).symm
  refine ⟨η,fun _ f hf ↦ ⟨_,u f,hf,(hu f).deg,(hu f).eq,eq f⟩,?_⟩
  intro n e z hz v _
  obtain ⟨f,hf⟩ := L.cover (e.symm z)
  have ht : Tests (L.dom f) e.symm z := ⟨(e.symm_regAt hz).smoothAt,hf⟩
  let a := fun y ↦ φ (e.symm y) - lns (f (e.symm y))
  have he : (u f).value ∘ e.symm =ᶠ[𝓝 z] fun y ↦ (a y : ℂ) := by
    filter_upwards [ht.eventually] with y hy using (hu f).eq _ hy.mem
  rw [← eval_restr (β := η) (le := le_top) ht, ← eq, eval_ddbar (hu f).deg hz hf,
    chernEval_congr he]
  obtain ⟨ha,hc⟩ := h _ f hf
  have hs : ContDiffAt ℝ ∞ a z := (ha.comp ht.smoothAt).contDiffAt
  apply chern_contact (hs.of_le (by simp))
  let γ := fun t : ℂ ↦ z + t • v
  have hγ : HolAt γ 0 := holAt_iff.mpr (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have h₀ : γ 0 = z := by simp [γ]
  have hm : HolAt e.symm (γ 0) := h₀.symm ▸ e.symm_regAt hz
  exact hc _ (hm.comp hγ) (congrArg e.symm h₀)
end Local

section Collar
variable {Y : Type} [TopologicalSpace Y] [Plots Y] {L : Frames Y} {x : Y}
    {m : ℕ} {s : Fin m → Y → ℂ}

/-- Only holomorphic generation on the open collar. The functions are
unconstrained away from it. In particular no section of `L` is assumed. -/
def GeneratesNear (L : Frames Y) (s : Fin m → Y → ℂ) (x : Y) : Prop :=
  (∃ i, s i x ≠ 0) ∧ ∀ f, L.frame f x → ∀ i, HolAt (s i / f) x

def fs (s : Fin m → Y → ℂ) (y : Y) : ℝ := Real.log (∑ i, ‖s i y‖ ^ 2)

private theorem posSum {v : Fin m → ℂ} (h : ∃ i, v i ≠ 0) : 0 < ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩

/-- A single holomorphic linear combination supports the logarithmic
sum at the centre (Cauchy-Schwarz). No Fubini-Study identity is assumed. -/
private theorem contact_fs (u : Fin m → ℂ → ℂ) (h : ∀ i, AnalyticAt ℂ (u i) 0)
    (hp : 0 < ∑ i, ‖u i 0‖ ^ 2) : Contact (fs u) := by
  let a := ∑ i, ‖u i 0‖ ^ 2
  let g := fun t ↦ ∑ i, conj (u i 0) * u i t
  have ha : 0 < a := hp
  have he : g 0 = (a : ℂ) := by
    simp only [g,a,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hn : g 0 ≠ 0 := by rw [he]; exact Complex.ofReal_ne_zero.mpr ha.ne'
  have hg : AnalyticAt ℂ g 0 := Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (h i)
  apply ((Contact.lns_of_unit hg hn).add (Contact.const (-Real.log a))).mono
  · change Real.log (‖g 0‖ ^ 2) + -Real.log a = Real.log a
    rw [he,Complex.norm_real, Real.norm_eq_abs, sq_abs,Real.log_pow]; push_cast; ring
  · filter_upwards [hg.continuousAt.eventually_ne hn] with t ht
    have hc : ‖g t‖ ^ 2 ≤ a * ∑ i, ‖u i t‖ ^ 2 := by
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
      simp only [norm_mul, RCLike.norm_conj]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun i ↦ ‖u i 0‖) (fun i ↦ ‖u i t‖)
    have hk := pow_pos (norm_pos_iff.mpr ht) 2
    have hb : 0 < ∑ i, ‖u i t‖ ^ 2 := pos_of_mul_pos_right (hk.trans_le hc) ha.le
    have hb' := Real.log_le_log hk hc
    rw [Real.log_mul ha.ne' hb.ne'] at hb'
    change Real.log (‖g t‖ ^ 2) + -Real.log a ≤ Real.log (∑ i, ‖u i t‖ ^ 2)
    linarith

private theorem smooth_log {g : Y → ℝ} (hg : SmoothAt g x) (hn : g x ≠ 0) :
    SmoothAt (fun y ↦ Real.log (g y)) x := by
  have h : SmoothAt Real.log (g x) := smoothAt_iff.mpr
    ((eventually_ne_nhds hn).mono fun _ h ↦ Real.contDiffAt_log.mpr h)
  exact h.comp hg

private theorem smooth_sq {g : Y → ℂ} (hg : SmoothAt g x) :
    SmoothAt (fun y ↦ ‖g y‖ ^ 2) x := by
  have h : SmoothAt (fun z : ℂ ↦ ‖z‖ ^ 2) (g x) := smoothAt_iff.mpr
    (Eventually.of_forall fun _ ↦ contDiffAt_id.norm_sq (𝕜 := ℝ))
  exact h.comp hg

theorem GeneratesNear.good (hs : GeneratesNear L s x) : Good L (fs s) x := by
  intro f hf
  let u := fun i ↦ s i / f
  have hu : ∀ i, HolAt (u i) x := hs.2 f hf
  have hn := L.ne_zero hf
  obtain ⟨j,hj⟩ := hs.1
  have hp := posSum (v := fun i ↦ u i x) ⟨j,div_ne_zero hj hn⟩
  have he : fs u =ᶠ[𝓝 x] fun y ↦ fs s y - lns (f y) := by
    filter_upwards [L.persist hf,(hu j).continuousAt.eventually_ne
      (show u j x ≠ 0 from div_ne_zero hj hn)] with y hy hy'
    have hj' : s j y ≠ 0 := fun h ↦ hy' (by simp [u,h])
    have hp' := posSum (v := fun i ↦ s i y) ⟨j,hj'⟩
    simp only [fs,u,Pi.div_apply,norm_div,div_pow,← Finset.sum_div,lns]
    exact Real.log_div hp'.ne' (pow_pos (norm_pos_iff.mpr (L.ne_zero hy)) 2).ne'
  constructor
  · have hr : SmoothAt (fun y ↦ ∑ i, ‖u i y‖ ^ 2) x :=
      RegAt.sum fun i _ ↦ smooth_sq (hu i).smoothAt
    exact (smooth_log hr hp.ne').congr he
  · intro γ hγ h₀
    subst x
    exact (contact_fs (fun i ↦ u i ∘ γ) (fun i ↦ ((hu i).comp hγ).analyticAt) hp).congr
      (hγ.continuousAt.tendsto.eventually he)
end Collar

section Columns
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {n r : ℕ} {F : Cn n → Flag M} {z : Cn n} {p : ℤ}
    {u : Fin r → Cn n → V}

/-- A single chart, before taking any disc. -/
def cols (F : Cn n → Flag M) (p : ℤ) (u : Fin r → Cn n → V) (z : Cn n) :
    Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦
    (sg p : ℂ) * M.h ((F z).Q p (u i z)) ((F z).Q p (u j z))

open scoped ComplexOrder in
/-- Positivity at a point comes from the polarization, independently of
horizontality, of the kernel inclusion, and of the rank of the columns. -/
theorem cols_psd (F : Cn n → Flag M) (p : ℤ) (u : Fin r → Cn n → V) (z : Cn n) :
    (cols F p u z).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, cols, Matrix.of_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, M.symm.eq]
  intro x
  let w := ∑ i, x i • (F z).Q p (u i z)
  have he : star x ⬝ᵥ (cols F p u z).mulVec x = (sg p : ℂ) * M.h w w := by
    simp only [w, dotProduct, Matrix.mulVec, cols, Matrix.of_apply, Pi.star_apply,
      map_sum, map_smul, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, starRingEnd_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [he, Complex.nonneg_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have hw : w ∈ (F z).grade p := Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ ((F z).Q_mem p _)
  have hz := congrArg Complex.im (M.symm.eq w w)
  rw [Complex.conj_im] at hz
  exact ⟨(F z).grade_nonneg hw, by rw [show (M.h w w).im = 0 by linarith, mul_zero]⟩

private theorem analytic_col (h : Horizontal (fun w ↦ (F w).fil) z)
    {a : Cn n → V} (ha : AnalyticAt ℂ a z) :
    AnalyticAt ℝ (fun w ↦ (F w).Q p (a w)) z := by
  have hq : AnalyticAt ℝ (fun w ↦ (F w).Q p) z :=
    (Horizontal.analyticAt_P h p).sub (Horizontal.analyticAt_P h (p+1))
  have hb := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).analyticAt_bilinear
    ((F z).Q p,a z)
  exact hb.comp (f := fun w ↦ ((F w).Q p,a w)) (hq.prod ha.restrictScalars)

/-- The moving projection is real analytic. Thus smoothness of the
metric on the good set follows; it is not part of the column data. -/
theorem smooth_cols (h : Horizontal (fun w ↦ (F w).fil) z)
    (a : ∀ i, IsSection (fun w ↦ (F w).fil) z p (u i))
    (hd : (cols F p u z).det ≠ 0) :
    SmoothAt (fun w ↦ Real.log ‖(cols F p u w).det‖) z := by
  let c := fun i w ↦ (F w).Q p (u i w)
  have hs (i) (l : V →ₗ[ℂ] ℂ) : SmoothAt (fun w ↦ l (c i w)) z := by
    have ha := (l.toContinuousLinearMap.restrictScalars ℝ).analyticAt (c i z)
    have hx : AnalyticAt ℝ (fun w ↦ l (c i w)) z :=
      ha.comp (f := c i) (analytic_col h (a i).hol)
    exact smoothAt_iff.mpr (hx.eventually_analyticAt.mono fun _ hy ↦ hy.contDiffAt)
  have entry (i j) : SmoothAt (fun w ↦ cols F p u w i j) z := by
    let b := finBasis ℂ V
    have eq (w) : M.h (c i w) (c j w) =
        ∑ k, conj (b.coord k (c i w)) * M.h (b k) (c j w) := by
      conv_lhs => lhs; arg 2; rw [← b.sum_repr (c i w)]
      simp only [map_sum,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        Basis.coord_apply]
    change SmoothAt (fun w ↦ (sg p : ℂ) * M.h (c i w) (c j w)) z
    simp_rw [eq]
    exact RegAt.mul regAt_const (RegAt.sum fun k _ ↦
      (hs i (b.coord k)).conj.mul (hs j (M.h (b k))))
  have he : SmoothAt (fun w ↦ (cols F p u w).det) z := by
    simp only [Matrix.det_apply']
    exact RegAt.sum fun σ _ ↦ RegAt.mul regAt_const (RegAt.prod fun k _ ↦ entry (σ k) k)
  have hn : SmoothAt (fun t : ℂ ↦ ‖t‖) ((cols F p u z).det) :=
    smoothAt_iff.mpr ((eventually_ne_nhds hd).mono fun _ hy ↦ contDiffAt_id.norm ℂ hy)
  exact smooth_log (hn.comp (f := fun w ↦ (cols F p u w).det) he) (norm_ne_zero_iff.mpr hd)

/-- Contracting against a tangent of the source chart suffices, even for
non-immersive plots. This uses the derivative of the holomorphic lift,
not a choice of new lifts or new frames along each disc. -/
theorem contact_cols (h : Horizontal (fun w ↦ (F w).fil) z)
    (a : ∀ i, IsSection (fun w ↦ (F w).fil) z p (u i))
    (hd : (cols F p u z).det ≠ 0)
    (hk : ∀ v i, lowering F z v ((F z).Q p (u i z)) = 0)
    {γ : ℂ → Cn n} (hγ : AnalyticAt ℂ γ 0) (he : γ 0 = z) :
    Contact (fun t ↦ Real.log ‖(cols F p u (γ t)).det‖) := by
  subst z
  have hh := h.comp hγ
  have aa (i) : IsSection (fun t ↦ (F (γ t)).fil) 0 p (u i ∘ γ) :=
    ⟨(a i).hol.comp hγ,hγ.continuousAt.tendsto.eventually (a i).mem⟩
  have hl (i) : lowering (F ∘ γ) 0 1 (((F ∘ γ) 0).Q p ((u i ∘ γ) 0)) = 0 := by
    rw [lowering_section (F := F ∘ γ) hh (aa i),
      fderiv_comp _ (a i).hol.differentiableAt hγ.differentiableAt,
      ContinuousLinearMap.comp_apply, comp_apply, ← lowering_section h (a i), hk]
  obtain ⟨b,hb,hlim⟩ := levi_of_sections (F := F ∘ γ) hh aa hd hl
  exact Contact.of_limit hb hlim

variable {Y : Type} [TopologicalSpace Y] [Plots Y] {L : Frames Y} {φ : Y → ℝ} {y : Y}
    {X : Scheme.{0}} {E N : ModSh.{0,0,0} X.𝒪} {θ : E.Hom N} {S : E.Sub} {x : X.pt ℂ}

/-- Local column data at one good point, using just one holomorphic
parameter map `q` (e.g. a chart or a chart after modification), one lift
and one stalk evaluation. No family indexed by discs, no smoothness
hypothesis, and no data at any boundary point. -/
def ColumnAt (M : Model V) (θ : E.Hom N) (S : E.Sub) (r : ℕ) (x : X.pt ℂ)
    (G : Y → Matrix (Fin r) (Fin r) ℂ) (y : Y) : Prop :=
  ∃ (n : ℕ) (q : Y → Cn n) (F : Cn n → Flag M) (p : ℤ) (u : Fin r → Cn n → V)
    (read : E x.support →ₛₗ[x.evalOs] V),
    HolAt q y ∧ Horizontal (fun z ↦ (F z).fil) (q y) ∧
    (∀ i, IsSection (fun z ↦ (F z).fil) (q y) p (u i)) ∧ (cols F p u (q y)).det ≠ 0 ∧
    (∀ v, ∃ contract : N x.support →ₛₗ[x.evalOs] V,
      ∀ w, lowering F (q y) v (read w) = contract (θ x.support w)) ∧
    (∀ i, (F (q y)).Q p (u i (q y)) ∈ Submodule.span ℂ
      (Set.range fun w : S.stalk x.support ↦ read w.val)) ∧
    ∀ᶠ t in 𝓝 y, G t = cols F p u (q t)

/-- The coefficient allows powers. The actual local frame absorbs
changes by holomorphic units. `GramCover` below constructs this datum
from local matrices, without a global weight as input. -/
def GramAt (M : Model V) (θ : E.Hom N) (S : E.Sub) (r : ℕ) (x : X.pt ℂ)
    (L : Frames Y) (φ : Y → ℝ) (y : Y) : Prop :=
  ∃ (G : Y → Matrix (Fin r) (Fin r) ℂ) (g : Y → ℂ) (c : ℝ),
    ColumnAt M θ S r x G y ∧ L.frame g y ∧ 0 < c ∧ ∀ᶠ t in 𝓝 y,
      φ t - lns (g t) = c * Real.log ‖(G t).det‖

theorem GramAt.good (hg : GramAt M θ S r x L φ y) (hk : S ≤ θ.ker) : Good L φ y := by
  obtain ⟨G,g,c,⟨n,q,F,p,u,read,hq,h,a,hd,he,hs,hG⟩,hg,hc,hφ⟩ := hg
  have hz (v) : Submodule.span ℂ (Set.range fun w : S.stalk x.support ↦ read w.val) ≤
      LinearMap.ker (lowering F (q y) v) := by
    obtain ⟨contract,hv⟩ := he v
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    have hw : θ x.support w.val = 0 := ModSh.Sub.le_def.mp hk x.support w.property
    change lowering F (q y) v (read w.val) = 0
    rw [hv,hw,map_zero]
  intro f hf
  have hr := L.ratio hg hf
  have hn : (g/f) y ≠ 0 := div_ne_zero (L.ne_zero hg) (L.ne_zero hf)
  have eq : (fun t ↦ c * Real.log ‖(cols F p u (q t)).det‖ + lns ((g/f) t)) =ᶠ[𝓝 y]
      fun t ↦ φ t - lns (f t) := by
    filter_upwards [hφ,L.persist hg,L.persist hf,hG] with t h₁ h₂ h₃ ht
    rw [ht] at h₁
    have hl := lns_mul (div_ne_zero (L.ne_zero h₂) (L.ne_zero h₃)) (L.ne_zero h₃)
    rw [div_mul_cancel₀ _ (L.ne_zero h₃)] at hl
    simp only [Pi.div_apply,← h₁,hl]; ring
  constructor
  · have hv := smooth_log (smooth_sq hr.smoothAt) (pow_pos (norm_pos_iff.mpr hn) 2).ne'
    exact (((regAt_const (c := c)).mul ((smooth_cols h a hd).comp hq.smoothAt)).add hv).congr eq
  · intro γ hγ h₀
    subst y
    have h₁ := contact_cols h a hd (fun v i ↦ hz v (hs i)) ((hq.comp hγ).analyticAt) rfl
    have h₂ := Contact.lns_of_unit (hr.comp hγ).analyticAt hn
    exact ((h₁.scale hc.le).add h₂).congr (hγ.continuousAt.tendsto.eventually eq)
end Columns

section Twist
variable {Y : Type} [TopologicalSpace Y] [Plots Y] {A B : HolLine Y}
    {f t : Y → ℂ} {φ : Y → ℝ} {x : Y}

private theorem frame_product (ht : (frames B).frame t x) (hf : (frames A).frame f x)
    (n : ℕ) : (frames (B * A ^ n)).frame (t * f ^ n) x := by
  obtain ⟨u,hu,rfl⟩ := ht
  obtain ⟨v,hv,rfl⟩ := hf
  refine ⟨u * v ^ n,?_,?_⟩
  · rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact hu.mul (hv.pow n)
  · rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow]

private theorem lns_product {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    lns (a * b ^ n) = lns a + n * lns b := by
  rw [lns_mul ha (pow_ne_zero n hb)]
  simp only [lns,norm_pow,pow_right_comm ‖b‖ n 2,Real.log_pow (‖b‖ ^ 2) n]

/-- The section `t` is only a frame on the good locus. No positivity
or even smoothness of a metric on the twisting line is required. -/
theorem Good.twist (h : Good (frames A) φ x) (ht : (frames B).frame t x) (n : ℕ) :
    Good (frames (B * A ^ n)) (fun z ↦ lns (t z) + n * φ z) x := by
  intro g hg
  obtain ⟨f,hf⟩ := (frames A).cover x
  let u := t * f ^ n
  let L := frames (B * A ^ n)
  have hu : L.frame u x := frame_product ht hf n
  have hr := L.ratio hu hg
  have hn : (u / g) x ≠ 0 := div_ne_zero (L.ne_zero hu) (L.ne_zero hg)
  have he : (fun z ↦ (n : ℝ) * (φ z - lns (f z)) + lns ((u / g) z)) =ᶠ[𝓝 x]
      fun z ↦ lns (t z) + n * φ z - lns (g z) := by
    filter_upwards [(frames A).persist hf,(frames B).persist ht,L.persist hg] with z hz hw hv
    have hg' := L.ne_zero hv
    have eq := lns_mul (div_ne_zero (L.ne_zero (frame_product hw hz n)) hg') hg'
    rw [div_mul_cancel₀ _ hg',Pi.mul_apply,Pi.pow_apply,
      lns_product ((frames B).ne_zero hw) ((frames A).ne_zero hz)] at eq
    change _ + lns (t z * f z ^ n / g z) = _
    linarith
  obtain ⟨hs,hc⟩ := h f hf
  constructor
  · have hv := smooth_log (smooth_sq hr.smoothAt) (pow_pos (norm_pos_iff.mpr hn) 2).ne'
    exact (((regAt_const (c := (n : ℝ))).mul hs).add hv).congr he
  · intro γ hγ h₀
    subst x
    exact (((hc γ hγ rfl).scale (Nat.cast_nonneg n)).add
      (Contact.lns_of_unit (hr.comp hγ).analyticAt hn)).congr (hγ.continuousAt.tendsto.eventually he)

private theorem good_frame (ht : (frames B).frame t x) :
    Good (frames B) (fun z ↦ lns (t z)) x := by
  have hg : GeneratesNear (frames B) (fun _ : Fin 1 ↦ t) x :=
    ⟨⟨0,(frames B).ne_zero ht⟩,fun _ hf _ ↦ (frames B).ratio ht hf⟩
  exact hg.good.congr (.of_forall fun z ↦ by simp [fs,lns])

/-- Multiply by a background weight. Only its germ is used. -/
theorem Good.mul {τ : Y → ℝ} (k : Good (frames B) τ x) (h : Good (frames A) φ x) :
    Good (frames (B * A)) (fun z ↦ τ z + φ z) x := by
  obtain ⟨b,hb⟩ := (frames B).cover x
  have hl := h.twist hb 1
  rw [pow_one, Nat.cast_one] at hl
  intro g hg
  obtain ⟨hs,hc⟩ := hl g hg
  obtain ⟨ht,hd⟩ := k b hb
  constructor
  · exact (ht.add hs).congr (.of_forall fun _ ↦ by ring)
  · intro γ hγ h₀
    exact ((hd γ hγ h₀).add (hc γ hγ h₀)).congr (.of_forall fun _ ↦ by ring)

theorem GeneratesNear.pow {m : ℕ} {s : Fin m → Y → ℂ}
    (h : GeneratesNear (frames A) s x) (k : ℕ) :
    GeneratesNear (frames (A ^ k)) (fun i ↦ (s i) ^ k) x := by
  obtain ⟨i,hi⟩ := h.1
  refine ⟨⟨i,pow_ne_zero k hi⟩,?_⟩
  intro g hg j
  obtain ⟨f,hf⟩ := (frames A).cover x
  have ht : (frames (A ^ k)).frame (f ^ k) x := by
    obtain ⟨u,hu,rfl⟩ := hf
    exact ⟨u ^ k,hu.pow k,by rw [Units.val_pow_eq_pow_val,map_pow]⟩
  apply (((h.2 f hf j).pow k).mul ((frames (A ^ k)).ratio ht hg)).congr
  filter_upwards [(frames (A ^ k)).persist ht] with z hz
  have hn : f z ^ k ≠ 0 := (frames (A ^ k)).ne_zero hz
  simp only [Pi.div_apply, Pi.pow_apply, div_pow]
  rw [← mul_div_assoc,div_mul_cancel₀ _ hn]

/-- Spending one defining section forces a downward pole at every fixed
power, even if the input weight grows to positive infinity. -/
theorem pole_of_slow {U : Set Y} {r : Y → ℝ} {ψ : Y → ℝ} {b : Y → ℂ}
    (hf : (frames A).frame f x) (hb : (frames B).frame b x)
    (hr : Tendsto r (𝓝[U] x) (𝓝 0)) (hp : ∀ᶠ z in 𝓝[U] x, 0 < r z)
    (he : ∀ᶠ z in 𝓝[U] x, r z = ‖t z‖ / ‖b z‖)
    (hs : Slow (𝓝[U] x) r (fun z ↦ Real.exp (φ z - lns (f z))))
    {n : ℕ} (hn : 0 < n) (hg : Good (frames (B * A ^ n)) ψ x) :
    Tendsto (fun z ↦ lns (t z) + (n : ℝ) * φ z - ψ z) (𝓝[U] x) atBot := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨C,hC,hbound⟩ := hs (n : ℝ)⁻¹ (inv_pos.mpr hn')
  have hl : Tendsto (fun z ↦ Real.log (r z)) (𝓝[U] x) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hr,hp⟩)
  have hc := (hg _ (frame_product hb hf n)).1.continuousAt.tendsto
  have lim := (hl.atBot_add (tendsto_const_nhds (x := (n : ℝ) * Real.log C))).atBot_add
    (hc.neg.mono_left nhdsWithin_le_nhds)
  refine tendsto_atBot_mono' _ ?_ lim
  filter_upwards [hp,he,hbound,((frames B).persist hb).filter_mono nhdsWithin_le_nhds,
    ((frames A).persist hf).filter_mono nhdsWithin_le_nhds] with z hz he' hle hb' hf'
  have hb₀ := (frames B).ne_zero hb'
  have ht : t z ≠ 0 := fun h ↦ by rw [he',h,norm_zero,zero_div] at hz; exact lt_irrefl _ hz
  have eq : lns (t z) = 2 * Real.log (r z) + lns (b z) := by
    rw [he',Real.log_div (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr hb₀),
      lns,lns,Real.log_pow,Real.log_pow]
    push_cast; ring
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hz _).ne', Real.log_rpow hz] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hn'.le
  rw [mul_add,← mul_assoc (n : ℝ) (-_),mul_neg,mul_inv_cancel₀ hn'.ne'] at hmul
  simp only [Pi.mul_apply,Pi.pow_apply, lns_product hb₀ ((frames A).ne_zero hf')]
  linarith
end Twist

section Algebraic
open Scheme.IdealSheafData
variable {Z : SchFT ℂ} {D : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ}

/-- Single Cartier section used for every power. Its value on the
boundary is immaterial: unitization is only for use off the divisor. -/
private def edgeUnit (D : Set Z.X) : (HolSheaf Z.ratPt).Rawˣ :=
  LineBundle.unitize ((Z.π.anHolMap cxPt).rawMap (boundarySection D))

private theorem edge_data (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier) :
    (∀ y : Z.ratPt, y.val.support ∉ D →
      (frames (Z.holLine cxPt (boundaryLine D))).frame (vals (edgeUnit D).val) y) ∧
    ∀ y : Z.ratPt, ∃ (a : Equation D y) (b : Z.ratPt → ℂ),
      (frames (Z.holLine cxPt (boundaryLine D))).frame b y ∧
      ∀ᶠ z in away D y, a.radius z = ‖vals (edgeUnit D).val z‖ / ‖b z‖ := by
  let m := (Z.π.anHolMap cxPt).rawMap
  let s := m (boundarySection D)
  have h (p : Z.ratPt) (hp : p.val.support ∉ D) : IsUnit (s p) := by
    apply vals_isUnit.mp
    rw [show s = (Z.π.anHolMap cxPt).rawMap (boundarySection D) from rfl,
      vals_hol,p.val.eval_ne_zero_iff,isUnit_boundarySection hd hc]
    exact hp
  refine ⟨fun p hp ↦ ⟨edgeUnit D,?_,rfl⟩,?_⟩
  · exact ((Z.π.anHolMap cxPt).reg_lineMap (cuts_boundary hc).reg p).unitize (h p hp)
  intro y
  obtain ⟨u,hu⟩ := (boundaryLine D).exists_frame y.val.support
  let u : Z.X.Rawˣ := u
  let a : Equation D y := ⟨(u⁻¹).val * boundarySection D,
    hu.frame_iff'.mp ((cuts_boundary hc).reg _),by
      rw [(cuts_boundary hc).stalk,Pi.mul_apply]
      exact (Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp (u⁻¹).isUnit y.val.support)
        (boundarySection D y.val.support)).symm⟩
  let v := Units.map m.toMonoidHom u
  refine ⟨a,vals v.val,⟨v,(Z.π.anHolMap cxPt).regAt_lineMap hu,rfl⟩,?_⟩
  filter_upwards [show ∀ᶠ z in away D y, z.val.support ∉ D from self_mem_nhdsWithin] with z hz
  have he : vals (edgeUnit D).val z = vals s z :=
    congrArg (fun a ↦ HolRing.value a) (LineBundle.unitize_apply (h z hz))
  rw [he,Equation.radius,← vals_hol Z cxPt]
  change ‖vals (m ((u⁻¹).val * boundarySection D)) z‖ = _
  rw [map_mul,show m (u⁻¹).val = (v⁻¹).val from rfl,map_mul,vals_inv,Pi.mul_apply,
    Pi.inv_apply,norm_mul,norm_inv,mul_comm,← div_eq_mul_inv]

/-- Only one local frame and one boundary equation per point. This is an
upper estimate on the exponential of the relative weight, not on its
reciprocal. No extension or boundedness at a point of the divisor. -/
def SlowAtEdge (D : Set Z.X) (A : Z.X.Line) (φ : Z.ratPt → ℝ) : Prop :=
  ∀ y : Z.ratPt, y.val.support ∈ D → ∃ (f : Z.ratPt → ℂ) (a : Equation D y),
    (frames (Z.holLine cxPt A)).frame f y ∧
      Slow (away D y) a.radius (fun z ↦ Real.exp (φ z - lns (f z)))

/-- Arbitrarily high powers, with any *fixed* auxiliary line `T`.
The generators are only required near the boundary. The neighbourhood,
number and functions may vary with the power. -/
def FixedCollars (D : Set Z.X) (A T : Z.X.Line) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ (W : Set Z.ratPt) (m : ℕ) (s : Fin m → Z.ratPt → ℂ),
    IsOpen W ∧ (∀ y : Z.ratPt, y.val.support ∈ D → y ∈ W) ∧
    ∀ y ∈ W, GeneratesNear (frames (Z.holLine cxPt (T * A ^ n))) s y

abbrev Collars (D : Set Z.X) (A : Z.X.Line) := FixedCollars D A (boundaryLine D)

/-- One family, for just one positive power of the original line. -/
def OneCollar (D : Set Z.X) (A : Z.X.Line) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ (W : Set Z.ratPt) (m : ℕ) (s : Fin m → Z.ratPt → ℂ),
    IsOpen W ∧ (∀ y : Z.ratPt, y.val.support ∈ D → y ∈ W) ∧
    ∀ y ∈ W, GeneratesNear (frames (Z.holLine cxPt (A ^ d))) s y

theorem OneCollar.powers (h : OneCollar D A) : FixedCollars D A 1 := by
  obtain ⟨d,hd,W,m,s,ho,hc,hg⟩ := h
  intro N
  refine ⟨d * (N+1), (Nat.lt_succ_self N).trans_le (Nat.le_mul_of_pos_left _ hd),
    W,m,fun i ↦ s i ^ (N+1),ho,hc,fun y hy ↦ ?_⟩
  rw [one_mul,pow_mul,map_pow]
  exact (hg y hy).pow (N+1)

private theorem good_of_generated {Y : Type} [TopologicalSpace Y] [Plots Y]
    [CompactSpace Y] {L : HolLine Y} (h : Generated L) :
    ∃ ψ, ∀ y, Good (frames L) ψ y := by
  classical
  choose s hs hu using h
  obtain ⟨I,_,hcover⟩ := isCompact_univ.elim_nhds_subcover
    (fun x ↦ {y | IsUnit (s x y)}) (fun x _ ↦ (hs x x).eventually_isUnit (hu x))
  let e := Fintype.equivFin ↥I
  let t := fun i ↦ vals (s (e.symm i).val)
  refine ⟨fs t,fun y ↦ GeneratesNear.good ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ y))
  refine ⟨⟨e ⟨i,hi⟩,?_⟩,fun g hg j ↦ vals_section (hs (e.symm j).val) y g hg⟩
  simp only [t, Equiv.symm_apply_apply]
  exact vals_isUnit.mpr hx

variable [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]

omit [IsIntegral Z.X] in
/-- The same high hyperplane power provides background weights with and
without the correction `L`. No generation assumption on `L` itself. -/
private theorem background (L : Z.X.Line) :
    ∃ (B : Z.X.Line) (τ ν : Z.ratPt → ℝ),
      (∀ y, Good (frames (Z.holLine cxPt B)) τ y) ∧
      ∀ y, Good (frames (Z.holLine cxPt (B * L))) ν y := by
  have := IsProjective.isProper Z.π
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := Z.π)
  obtain ⟨ω₀,hω⟩ := FS.reference (ι := ι)
  obtain ⟨hi,hm⟩ := FS_properties Z cxPt i hω
  have hh (T : Z.X.Line) := high (kform Z cxPt i ω₀) (frames (Z.holLine cxPt T)) _ hi hm
  obtain ⟨k,hk,hk'⟩ := ((hh 1).and (hh L)).exists
  obtain ⟨τ,hτ⟩ := good_of_generated (generated_twist hk)
  obtain ⟨ν,hν⟩ := good_of_generated (generated_twist hk')
  refine ⟨(i.lineMap (PSpace.O1 _)) ^ k,τ,ν,?_,?_⟩
  · rw [map_pow]
    simpa only [map_one, one_mul, zpow_natCast] using hτ
  · rw [mul_comm,map_mul,map_pow]
    simpa only [zpow_natCast] using hν

omit [Smooth Z.π] [IsProjective Z.π] in
/-- The fixed cost of the boundary is cancelled algebraically. -/
private theorem remove_twist (B : Z.X.Line)
    (h : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Approximable (B * A ^ n)) : Approximable A := by
  intro H hH r
  obtain ⟨k,_,he⟩ := hH.exists_eff_div (B ^ (r*2))
  obtain ⟨n,hn,hp⟩ := h k
  have ha : Big (H ^ n / B ^ (r*2)) := by
    have h' := (hH.pow (Nat.sub_pos_of_lt hn)).mul_eff he
    rwa [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hn.le] at h'
  have hb := hp.big_mul_pow ha (r*2)
  rw [mul_pow, ← mul_assoc, div_mul_cancel] at hb
  refine ⟨2,by decide,QEff.of_pow ?_ (Nat.zero_lt_of_lt hn)⟩
  rw [mul_pow, ← pow_mul A r 2, pow_right_comm A (r*2) n]
  exact hb.qEff

private theorem approximable_of_truncation {U W : Set Z.ratPt} {ψ : Z.ratPt → ℝ}
    (hu : IsOpen U) (hw : IsOpen W) (hcov : Uᶜ ⊆ W)
    (hφ : ∀ y ∈ U, Good (frames (Z.holLine cxPt A)) φ y)
    (hψ : ∀ y ∈ W, Good (frames (Z.holLine cxPt A)) ψ y)
    (hp : ∀ y ∉ U, Tendsto (fun z ↦ φ z - ψ z) (𝓝[U] y) atBot) : Approximable A := by
  have := IsProjective.isProper Z.π
  obtain ⟨χ,hχ,_⟩ := truncate hu hw hcov hφ hψ hp
  obtain ⟨η,hm,hp'⟩ := metric_of_good hχ
  exact SmoothMetric.approximable_of_semipositive Z cxPt ⟨χ,hm⟩ hp'

private theorem approximable_of_good_slow (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) {T : Z.X.Line} (hw : FixedCollars D A T) : Approximable A := by
  obtain ⟨ht,hb⟩ := edge_data hd hc
  obtain ⟨B,τ,ν,hτ,hν⟩ := background (boundaryLine D / T)
  let U := {y : Z.ratPt | y.val.support ∉ D}
  have hu : IsOpen U := hd.isOpen_compl.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  apply remove_twist (B * boundaryLine D)
  intro N
  obtain ⟨n,hn,W,m,s,ho,hcov,hgen⟩ := hw N
  let P := Z.holLine cxPt B * (Z.holLine cxPt (boundaryLine D) * Z.holLine cxPt A ^ n)
  have hP : Z.holLine cxPt (B * boundaryLine D * A ^ n) = P := by
    rw [mul_assoc,map_mul,map_mul,map_pow]
  have hψ (y) (hy : y ∈ W) : Good (frames P) (fun z ↦ ν z + fs s z) y := by
    have h' := (hν y).mul (hgen y hy).good
    rw [← map_mul,mul_assoc,← mul_assoc (boundaryLine D / T),div_mul_cancel,
      ← mul_assoc B,hP] at h'
    exact h'
  let t := vals (edgeUnit D).val
  refine ⟨n,hn,approximable_of_truncation (φ := fun z ↦ τ z + (lns (t z) + n * φ z))
    (ψ := fun z ↦ ν z + fs s z) hu ho (fun y hy ↦ hcov y (not_not.mp hy)) ?_ ?_ ?_⟩
  · rw [hP]; exact fun y hy ↦ (hτ y).mul ((h y hy).twist (ht y hy) n)
  · rw [hP]; exact hψ
  intro y hy
  have hy' : y.val.support ∈ D := not_not.mp hy
  obtain ⟨f,a,hf,ha⟩ := hs y hy'
  obtain ⟨b,g,hg,he⟩ := hb y
  have hr := b.holAt_evalFn.continuousAt.tendsto.norm
  rw [b.evalFn_zero hd hy',norm_zero] at hr
  have hslow := (Slow.equation_iff_of_tendsto (tendsto_id (x := away D y)) hd a b _).mp ha
  have hflat := good_frame (frame_product hg hf n)
  have hlim := pole_of_slow hf hg (hr.mono_left nhdsWithin_le_nhds) (b.pos hd) he hslow
    (Nat.zero_lt_of_lt hn) hflat
  have hcont := ((hτ y).mul hflat).diff (hψ y (hcov y hy'))
  apply (hlim.atBot_add (hcont.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  exact .of_forall fun z ↦ by dsimp only [t]; ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X : Scheme.{0}} {E N : ModSh.{0,0,0} X.𝒪} {θ : E.Hom N} {S : E.Sub}
    {r : ℕ} {ρ : Z.ratPt → X.pt ℂ}

/-- Arbitrary bad set, with downward poles. A single collar suffices. -/
theorem approximable_of_singular {U W : Set Z.ratPt} {m : ℕ} {s : Fin m → Z.ratPt → ℂ}
    (hk : S ≤ θ.ker) (hu : IsOpen U) (hw : IsOpen W) (hcov : Uᶜ ⊆ W)
    (hg : ∀ y ∈ U, GramAt M θ S r (ρ y) (frames (Z.holLine cxPt A)) φ y)
    (hs : ∀ y ∈ W, GeneratesNear (frames (Z.holLine cxPt A)) s y)
    (hp : ∀ y ∉ U, Tendsto (fun z ↦ φ z - fs s z) (𝓝[U] y) atBot) : Approximable A :=
  approximable_of_truncation hu hw hcov (fun y hy ↦ (hg y hy).good hk)
    (fun y hy ↦ (hs y hy).good) hp

/-- Cartier boundary: the original weight may grow upwards. The only
bound is a one-sided zero-weight estimate. In particular smooth extension,
a global curvature form and tests on discs are not inputs. -/
theorem approximable_of_slow {T : Z.X.Line} (hk : S ≤ θ.ker) (hd : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier)
    (hg : ∀ y : Z.ratPt, y.val.support ∉ D →
      GramAt M θ S r (ρ y) (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) (hw : FixedCollars D A T) : Approximable A :=
  approximable_of_good_slow hd hc (fun y hy ↦ (hg y hy).good hk) hs hw
end Algebraic

section Finite
/-- Simultaneous local trivialization over a finite set by separation,
without a global section or any compatibility of the separate frames. -/
private theorem finite_generators {Y : Type} [TopologicalSpace Y] [Plots Y] [T2Space Y]
    [CompactSpace Y] (L : Frames Y) {T : Set Y} (ht : T.Finite) :
    ∃ (W : Set Y) (t : Y → ℂ), IsOpen W ∧ T ⊆ W ∧
      ∀ y ∈ W, GeneratesNear L (fun _ : Fin 1 ↦ t) y := by
  classical
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨∅,0,isOpen_empty,Set.empty_subset _,fun _ h ↦ h.elim⟩
  | @insert x S hx hs ih =>
    obtain ⟨W,t,hw,hi,hg⟩ := ih
    obtain ⟨f,hf⟩ := L.cover x
    obtain ⟨U,V,hu,hv,ha,hb,hd⟩ := normal_separation isClosed_singleton hs.isClosed
      (Set.disjoint_singleton_left.mpr hx)
    refine ⟨(U ∩ (L.dom f : Set Y)) ∪ (V ∩ W),fun z ↦ if z ∈ U then f z else t z,
      (hu.inter (L.dom f).isOpen).union (hv.inter hw),Set.insert_subset
        (.inl ⟨ha (Set.mem_singleton _),hf⟩) (fun y hy ↦ .inr ⟨hb hy,hi hy⟩),?_⟩
    rintro y (⟨hy,hfy⟩|⟨hy,hy'⟩)
    · refine ⟨⟨0,by simp only [ite_eq_left hy]; exact L.ne_zero hfy⟩,fun g hg _ ↦ (L.ratio hfy hg).congr ?_⟩
      filter_upwards [hu.mem_nhds hy] with z hz
      simp only [Pi.div_apply,ite_eq_left hz]
    · have hh := hg y hy'
      obtain ⟨j,hj⟩ := hh.1
      refine ⟨⟨j,by simp only [ite_eq_right (Set.disjoint_left.mp hd.symm hy)]; exact hj⟩,
        fun g h i ↦ (hh.2 g h i).congr ?_⟩
      filter_upwards [hv.mem_nhds hy] with z hz
      simp only [Pi.div_apply,ite_eq_right (Set.disjoint_left.mp hd.symm hz)]

variable {Z : SchFT ℂ} [IsProjective Z.π] {D : Set Z.X}

theorem collars_of_finite (A : Z.X.Line) (hf : D.Finite) : Collars D A := by
  have := IsProjective.isProper Z.π
  intro N
  obtain ⟨W,t,hw,hi,hg⟩ := finite_generators
    (frames (Z.holLine cxPt (boundaryLine D * A ^ (N+1)))) (hf.preimage Z.support_injective.injOn)
  exact ⟨N+1, Nat.lt_succ_self _,W,1,fun _ ↦ t,hw,fun _ hy ↦ hi hy,hg⟩

/-- In dimension at most one no auxiliary generation hypothesis remains. -/
theorem collars_of_curve (A : Z.X.Line) (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hdim : topologicalKrullDim Z.X ≤ 1) : Collars D A := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  apply collars_of_finite
  simpa only [compl_compl] using
    Positive.Modification.finite_complement hdim hd.isClosed.isOpen_compl hd.dense_compl
end Finite

section Matrices
variable {Z : SchFT ℂ} {D : Set Z.X} {A : Z.X.Line} {r : ℕ} {ι : Type}

/-- Growth is tested before taking the determinant. The empty determinant
is allowed, and only an eventual equality with the Gram matrices is needed. -/
theorem slow_det (hd : IsClosed D) {y : Z.ratPt} (a : Equation D y)
    (G : Z.ratPt → Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ i j, Slow (away D y) a.radius (fun z ↦ ‖G z i j‖)) :
    Slow (away D y) a.radius (fun z ↦ ‖(G z).det‖) := by
  let v := fun (σ : Equiv.Perm (Fin r)) (z : Z.ratPt) ↦ ∏ i, G z (σ i) i
  have hs (σ) : Slow (away D y) a.radius (fun z ↦ ‖v σ z‖) := by
    simp only [v,norm_prod]
    have ha : ContinuousAt a.radius y := a.holAt_evalFn.continuousAt.norm
    have hu := ha.tendsto.eventually_lt_const (lt_add_one _)
    exact Slow.fintype_prod (f := fun i z ↦ ‖G z (σ i) i‖) (a.pos hd)
      (B := a.radius y + 1) (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
      ((hu.mono fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds)
      (fun _ _ ↦ norm_nonneg _) (fun i ↦ h (σ i) i)
  simp only [Matrix.det_apply']
  exact Slow.combination (V := fun _ ↦ ℂ) (u := fun (σ : Equiv.Perm (Fin r)) _ ↦
      ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ)) (t := fun σ ↦ ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ)) (v := v) (a.pos hd) hs (fun _ ↦ tendsto_const_nhds)

/-- Concrete local frame matrices on a cover of the compactification.
Only pointwise congruence and the dual determinant transition on the
complement; the matrices are irrelevant on the boundary. -/
structure GramCover (D : Set Z.X) (A : Z.X.Line) (r : ℕ) (ι : Type) where
  region : ι → Set Z.ratPt
  opened : ∀ i, IsOpen (region i)
  cover : ∀ y, ∃ i, y ∈ region i
  frame : ι → Z.ratPt → ℂ
  regular : ∀ i y, y ∈ region i → (frames (Z.holLine cxPt A)).frame (frame i) y
  mat : ι → Z.ratPt → Matrix (Fin r) (Fin r) ℂ
  transition : ∀ i j y, y ∈ region i → y ∈ region j → y.val.support ∉ D →
    ∃ P : Matrix (Fin r) (Fin r) ℂ, frame i y = P.det * frame j y ∧
      mat j y = P.conjTranspose * mat i y * P

namespace GramCover
variable (C : GramCover D A r ι)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X : Scheme.{0}} {E N : ModSh.{0,0,0} X.𝒪} {θ : E.Hom N} {S : E.Sub}
    {ρ : Z.ratPt → X.pt ℂ}

def size (y : Z.ratPt) : ℝ :=
  let i := (C.cover y).choose
  ‖C.frame i y‖ ^ 2 * ‖(C.mat i y).det‖

def weight (y : Z.ratPt) : ℝ := Real.log (C.size y)

theorem size_eq {y : Z.ratPt} {i : ι} (hi : y ∈ C.region i) (hy : y.val.support ∉ D) :
    C.size y = ‖C.frame i y‖ ^ 2 * ‖(C.mat i y).det‖ := by
  obtain ⟨P,hf,hg⟩ := C.transition i _ y hi (C.cover y).choose_spec hy
  simp only [size,hg,hf,Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star]
  ring

def Interior (M : Model V) (θ : E.Hom N) (S : E.Sub) (ρ : Z.ratPt → X.pt ℂ) : Prop :=
  ∀ y : Z.ratPt, y.val.support ∉ D → ∃ i, y ∈ C.region i ∧
    ColumnAt M θ S r (ρ y) (C.mat i) y

def Entries : Prop :=
  ∀ y : Z.ratPt, y.val.support ∈ D → ∃ i, y ∈ C.region i ∧ ∃ a : Equation D y,
    ∀ j k, Slow (away D y) a.radius (fun z ↦ ‖C.mat i z j k‖)

/-- Only squared lengths of the individual columns, measured in one
chart at each boundary point. -/
def Diagonals : Prop :=
  ∀ y : Z.ratPt, y.val.support ∈ D → ∃ i, y ∈ C.region i ∧ ∃ a : Equation D y,
    ∀ j, Slow (away D y) a.radius (fun z ↦ ‖C.mat i z j j‖)

/-- Ordinary zero-weight column bounds suffice. The vector realizations
can depend on the punctured point; no smooth Hilbert trivialization is needed. -/
theorem entries_of_vectors (hd : IsClosed D)
    (h : ∀ y : Z.ratPt, y.val.support ∈ D → ∃ i, y ∈ C.region i ∧ ∃ (a : Equation D y)
      (d : ℕ) (w : Fin r → Z.ratPt → EuclideanSpace ℂ (Fin d)),
      (∀ j, Slow (away D y) a.radius (fun z ↦ ‖w j z‖)) ∧
      ∀ᶠ z in away D y, ∀ j k, C.mat i z j k = inner ℂ (w j z) (w k z)) : C.Entries := by
  intro y hy
  obtain ⟨i,hi,a,d,w,hs,he⟩ := h y hy
  refine ⟨i,hi,a,fun j k ↦ ((hs j).mul (hs k) (a.pos hd)
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _)).mono ?_⟩
  filter_upwards [he] with z hz
  rw [hz j k]
  exact norm_inner_le_norm _ _

variable {C}

theorem Entries.diagonals (h : C.Entries) : C.Diagonals := by
  intro y hy
  obtain ⟨i,hi,a,ha⟩ := h y hy
  exact ⟨i,hi,a,fun j ↦ ha j j⟩

open scoped MatrixOrder ComplexOrder in
private theorem entry_le {G : Matrix (Fin r) (Fin r) ℂ} (hp : G.PosSemidef) (j k : Fin r) :
    ‖G j k‖ ≤ ‖G j j‖ + ‖G k k‖ := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hp)
  let v : Fin r → EuclideanSpace ℂ (Fin r) := fun i ↦ WithLp.toLp 2 (fun a ↦ B a i)
  have he (i l) : G i l = inner ℂ (v i) (v l) := by
    rw [hB,Matrix.star_eq_conjTranspose, Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [RCLike.inner_apply, Matrix.conjTranspose_apply, starRingEnd_apply, mul_comm]
  rw [he j k,he j j,he k k,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    norm_pow,norm_pow,RCLike.norm_ofReal,RCLike.norm_ofReal,abs_norm,abs_norm]
  exact (norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖v j‖ - ‖v k‖)])

open scoped ComplexOrder in
/-- The chart exhibiting the horizontal lift need not be the growth chart. -/
theorem Interior.psd (h : C.Interior M θ S ρ) {i : ι} {y : Z.ratPt}
    (hi : y ∈ C.region i) (hy : y.val.support ∉ D) : (C.mat i y).PosSemidef := by
  obtain ⟨j,hj,n,q,F,p,u,read,_,_,_,_,_,_,he⟩ := h y hy
  obtain ⟨P,_,hg⟩ := C.transition j i y hj hi hy
  rw [hg,he.self_of_nhds]
  exact (cols_psd _ _ _ _).conjTranspose_mul_mul_same _

theorem Interior.entries (h : C.Interior M θ S ρ) (hg : C.Diagonals) : C.Entries := by
  intro y hy
  obtain ⟨i,hi,a,ha⟩ := hg y hy
  refine ⟨i,hi,a,fun j k ↦ ((ha j).add (ha k)).mono ?_⟩
  filter_upwards [((C.opened i).eventually_mem hi).filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ z in away D y, z.val.support ∉ D from self_mem_nhdsWithin] with z hz' hz
  exact entry_le (h.psd hz' hz) j k

theorem Interior.positive (h : C.Interior M θ S ρ) (y : Z.ratPt) (hy : y.val.support ∉ D) :
    0 < C.size y := by
  obtain ⟨i,hi,n,q,F,p,u,read,_,_,_,hd,_,_,he⟩ := h y hy
  rw [C.size_eq hi hy, he.self_of_nhds]
  exact mul_pos (pow_pos (norm_pos_iff.mpr ((frames _).ne_zero (C.regular i y hi))) _)
    (norm_pos_iff.mpr hd)

theorem Interior.gramAt (h : C.Interior M θ S ρ) (hd : IsClosed D)
    (y : Z.ratPt) (hy : y.val.support ∉ D) :
    GramAt M θ S r (ρ y) (frames (Z.holLine cxPt A)) C.weight y := by
  obtain ⟨i,hi,hcol⟩ := h y hy
  refine ⟨C.mat i,C.frame i,1,hcol,C.regular i y hi,one_pos,?_⟩
  have ho : IsOpen {z : Z.ratPt | z.val.support ∉ D} :=
    hd.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
  filter_upwards [ho.mem_nhds hy,(C.opened i).mem_nhds hi] with z hz hz'
  have hp := h.positive z hz
  rw [C.size_eq hz' hz] at hp
  rw [weight,C.size_eq hz' hz, Real.log_mul (left_ne_zero_of_mul hp.ne')
    (right_ne_zero_of_mul hp.ne'),lns,add_sub_cancel_left,one_mul]

theorem Interior.slow (h : C.Interior M θ S ρ) (hd : IsClosed D) (hs : C.Entries) :
    SlowAtEdge D A C.weight := by
  intro y hy
  obtain ⟨i,hi,a,ha⟩ := hs y hy
  refine ⟨C.frame i,a,C.regular i y hi,(slow_det hd a _ ha).mono ?_⟩
  filter_upwards [((C.opened i).eventually_mem hi).filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ z in away D y, z.val.support ∉ D from self_mem_nhdsWithin] with z hz' hz
  have hp := h.positive z hz
  have hf := pow_pos (norm_pos_iff.mpr ((frames _).ne_zero (C.regular i z hz'))) 2
  rw [weight,Real.exp_sub,Real.exp_log hp,lns,Real.exp_log hf,C.size_eq hz' hz,
    mul_div_cancel_left₀ _ hf.ne']

/-- Positivity of the algebraic line from the Gram matrices, with an
arbitrary fixed auxiliary twist on the neighbourhood of the divisor. -/
theorem Interior.approximable [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]
    (h : C.Interior M θ S ρ) (hk : S ≤ θ.ker) (hd : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier)
    (he : C.Diagonals) {T : Z.X.Line} (hw : FixedCollars D A T) : Approximable A :=
  approximable_of_slow hk hd hc (h.gramAt hd) (h.slow hd (h.entries he)) hw
end GramCover
end Matrices

#print axioms slow_det
#print axioms GramCover.size_eq
#print axioms GramCover.entries_of_vectors
#print axioms cols_psd
#print axioms GramCover.Interior.psd
#print axioms GramCover.Interior.entries
#print axioms GramCover.Interior.gramAt
#print axioms GramCover.Interior.slow
#print axioms GramCover.Interior.approximable
#print axioms GeneratesNear.pow
#print axioms Good.mul
#print axioms OneCollar.powers
#print axioms background

#print axioms ramp_support
#print axioms Contact.join
#print axioms chern_contact
#print axioms truncate
#print axioms metric_of_good
#print axioms GeneratesNear.good
#print axioms smooth_cols
#print axioms contact_cols
#print axioms GramAt.good
#print axioms Good.twist
#print axioms pole_of_slow
#print axioms approximable_of_singular
#print axioms approximable_of_slow
#print axioms collars_of_finite
#print axioms collars_of_curve
end Positive.Active.Deng.SatSingular

/-! ## The marked terminal saturation, before and after modification -/
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "F₁" => frames (X.T.B.Z.holLine cxPt D₁⁻¹)
local notation "Δ₁" => X.T.B.μ.hom ⁻¹' X.W.edge

/-- No smooth metric or test on a disc is supplied, even on the original
sheet. `U` can exclude a rank drop locus as well as the boundary. -/
theorem block_of_singular {φ : X.T.B.Z.ratPt → ℝ} {U W : Set X.T.B.Z.ratPt}
    {m : ℕ} {s : Fin m → X.T.B.Z.ratPt → ℂ}
    (ho : IsOpen U) (hw : IsOpen W) (hcov : Uᶜ ⊆ W)
    (hg : ∀ y ∈ U, GramAt M θ₁ S₁ R₁ y.val F₁ φ y)
    (hs : ∀ y ∈ W, GeneratesNear F₁ s y)
    (hp : ∀ y ∉ U, Tendsto (fun z ↦ φ z - fs s z) (𝓝[U] y) atBot) : X.BlockDet := by
  apply A.block_of_sat hu
  exact approximable_of_singular (ρ := fun y : X.T.B.Z.ratPt ↦ y.val)
    (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB) ho hw hcov hg hs hp

/-- `Δ₁` is the full inverse image, not just the active boundary. -/
theorem block_of_slow {φ : X.T.B.Z.ratPt → ℝ}
    (hg : ∀ y : X.T.B.Z.ratPt, y.val.support ∉ Δ₁ → GramAt M θ₁ S₁ R₁ y.val F₁ φ y)
    (hs : SlowAtEdge Δ₁ D₁⁻¹ φ) {T : X.T.B.Z.X.Line} (hw : FixedCollars Δ₁ D₁⁻¹ T) : X.BlockDet := by
  apply A.block_of_sat hu
  exact approximable_of_slow (ρ := fun y : X.T.B.Z.ratPt ↦ y.val)
    (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB) X.T.B.full_snc.isClosed X.T.B.full_snc.isCartier
    hg hs hw

/-- For a curve this needs only the local columns and a one-sided upper
estimate, besides the original marked grading and its upper power. -/
theorem block_of_slow_curve {φ : X.T.B.Z.ratPt → ℝ}
    (hdim : topologicalKrullDim X.T.B.Z.X ≤ 1)
    (hg : ∀ y : X.T.B.Z.ratPt, y.val.support ∉ Δ₁ → GramAt M θ₁ S₁ R₁ y.val F₁ φ y)
    (hs : SlowAtEdge Δ₁ D₁⁻¹ φ) : X.BlockDet :=
  A.block_of_slow hu hg hs (collars_of_curve _ X.T.B.full_snc hdim)

/-- On a modification we use the corrected dual line, but no local
freeness of the image upstairs or downstairs. The readout and the
Higgs arrow are still those of the original sheet. -/
theorem block_of_modified_slow {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]
    (g : Z ⟶ X.T.B.Z) (hg : Birat g.hom) {J' : Z.X.IdealSheafData} (hJ : J'.IsCartier)
    {D : Set Z.X} (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier) {φ : Z.ratPt → ℝ}
    (hcols : ∀ y : Z.ratPt, y.val.support ∉ D → GramAt M θ₁ S₁ R₁ (g.pt y).val
      (frames (Z.holLine cxPt (g.hom.lineMap D₁⁻¹ / cartierLine J'))) φ y)
    (hs : SlowAtEdge D (g.hom.lineMap D₁⁻¹ / cartierLine J') φ)
    {T : Z.X.Line}
    (hw : FixedCollars D (g.hom.lineMap D₁⁻¹ / cartierLine J') T) : X.BlockDet := by
  have hp := approximable_of_slow (ρ := fun y : Z.ratPt ↦ (g.pt y).val)
    (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB) hd hc hcols hs hw
  have ha := hp.mul_eff (SmoothMetric.eff_cartier hJ)
  rw [div_mul_cancel] at ha
  have : IsProper (g.hom ≫ X.T.B.Z.π) := by rw [g.over]; exact IsProjective.isProper Z.π
  have := IsProper.of_comp g.hom X.T.B.Z.π
  exact A.block_of_sat hu (SmoothMetric.approximable_of_pull X.T.B.Z hg ha)

/-- No global weight, curvature form, determinant bound, or family of
one-dimensional comparison tests. Only the diagonal entries need bounds. -/
theorem sat_of_gram_cover {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val))
    (he : C.Diagonals) {T : X.T.B.Z.X.Line} (hw : FixedCollars Δ₁ D₁⁻¹ T) :
    Approximable D₁⁻¹ :=
  hi.approximable (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB)
    X.T.B.full_snc.isClosed X.T.B.full_snc.isCartier he hw

theorem block_of_gram_cover {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val))
    (he : C.Diagonals) {T : X.T.B.Z.X.Line} (hw : FixedCollars Δ₁ D₁⁻¹ T) : X.BlockDet :=
  A.block_of_sat hu (A.sat_of_gram_cover hu C hi he hw)

/-- Alternative to an unbounded sequence of twists: just one family on
one neighbourhood for one positive power of the *untwisted* line. -/
theorem block_of_gram_cover_one {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val))
    (he : C.Diagonals) (hw : OneCollar Δ₁ D₁⁻¹) : X.BlockDet :=
  A.block_of_gram_cover hu C hi he hw.powers

theorem block_of_gram_cover_curve {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val))
    (he : C.Diagonals) (hdim : topologicalKrullDim X.T.B.Z.X ≤ 1) : X.BlockDet :=
  A.block_of_gram_cover hu C hi he (collars_of_curve _ X.T.B.full_snc hdim)

theorem block_of_modified_gram_cover {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π]
    [IsIntegral Z.X] (g : Z ⟶ X.T.B.Z) (hg : Birat g.hom)
    {J' : Z.X.IdealSheafData} (hJ : J'.IsCartier)
    {D : Set Z.X} (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    {ι : Type} (C : GramCover D (g.hom.lineMap D₁⁻¹ / cartierLine J') R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : Z.ratPt ↦ (g.pt y).val))
    (he : C.Diagonals) {T : Z.X.Line}
    (hw : FixedCollars D (g.hom.lineMap D₁⁻¹ / cartierLine J') T) : X.BlockDet :=
  A.block_of_modified_slow hu g hg hJ hd hc (hi.gramAt hd) (hi.slow hd (hi.entries he)) hw

#print axioms sat_of_gram_cover
#print axioms block_of_gram_cover
#print axioms block_of_gram_cover_one
#print axioms block_of_gram_cover_curve
#print axioms block_of_modified_gram_cover
#print axioms block_of_singular
#print axioms block_of_slow
#print axioms block_of_slow_curve
#print axioms block_of_modified_slow
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
