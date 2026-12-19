import DengBasePositive

/-! # Trace tests for marked powers in arbitrary dimension

We solve a scalar Poisson equation on the compactification. The reference
metric is arbitrary: no smooth extension of the marked length is used.
The trace gives a positive linear slope for the first mixed degree. We
obtain ampleness in algebraic rank one. In arbitrary rank we compute the
Hodge defect as a squared norm and reduce bigness to a scalar pinching
inequality, allowing a rationally effective correction. These statements
use analytic curvature integrals; no cycle comparison is assumed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
open Scheme.IdealSheafData Deng.SmoothMetric
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 850000

namespace Deng.SmoothMetric
open TopologicalSpace Analytic.Form
open scoped ComplexOrder
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
  [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] {ξ : Form Y} {s : ℕ}

/-- Kähler trace of the harmonic part, with the (unnormalized) convention
`traceDegree τ x τ.form = dim Y`. It is constant on a connected manifold. -/
def traceDegree (τ : KForm Y) (x : Y) (ξ : Form Y) : ℝ :=
  ((τ.Λ (τ.P ξ)).value x).re

omit [T2Space Y] [CompactSpace Y] in
private theorem constant_of_closed (x : Y) {α : Form Y} (ha : α.HasDeg 0) (hc : Form.d α = 0) :
    α = α.value x • (1 : Form Y) := by
  have h : IsLocallyConstant α.value := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    obtain ⟨W,hy,le,eq⟩ := local_poincare_zero ha hc (show y ∈ (⊤ : Opens Y) from trivial)
    filter_upwards [W.isOpen.eventually_mem hy] with z hz
    rw [← value_restr le α hz,eq,value_algebraMap _ hz]
  apply ha.ext (hasDeg_one.smul _)
  intro y hy
  rw [value_smul, value_one hy, mul_one]
  exact h.apply_eq_of_preconnectedSpace y x

omit [PreconnectedSpace Y] in
/-- Real Green potential for the trace; the negative sign is due to OAI's
nonnegative Laplacian and its `i/(2π)` convention for `ddbar`. -/
theorem poisson_trace (τ : KForm Y) {b : Form Y} (h : b.HasDeg 0) (hr : bar b = b) :
    ∃ u : Form Y, u.HasDeg 0 ∧ bar u = u ∧ τ.Λ (ddbar u) = b - τ.P b := by
  have hd := τ.G_deg h
  have he : τ.η (τ.G b) = 0 := (τ.η_deg hd).eq_zero_of_neg (by decide)
  have ht : τ.Λ (dbar (τ.G b)) = 0 := (τ.Λ_deg hd.dbar).eq_zero_of_neg (by decide)
  refine ⟨(-4 * Real.pi : ℂ) • τ.G b, hd.smul _, ?_, ?_⟩
  · rw [bar_smul,← τ.G_comm _ τ.lap_bar,hr,map_mul,map_neg,map_ofNat,Complex.conj_ofReal]
  · rw [τ.P_apply,sub_sub_cancel,τ.lap_eq_dbar,he,map_zero,zero_add,τ.η_apply,ht,
      map_zero,sub_zero,ddbar_smul,ddbar,map_smul,map_smul,smul_smul]
    congr 1
    field_simp
    ring

private theorem top_average (hd : PureDim Y s) (τ : KForm Y) (x : Y) {b : Form Y}
    (hb : b.HasDeg 0) : manifoldIntegral (τ.form ^ s * b) =
      (τ.P b).value x * manifoldIntegral (τ.form ^ s) := by
  have he (m : ℕ) : τ.P (τ.form ^ m * b) = τ.form ^ m * τ.P b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_assoc,mul_assoc,← τ.L_apply,τ.P_comm _ τ.lap_L,ih,τ.L_apply]
  have cl : Form.d (τ.form ^ s * b) = 0 :=
    ((τ.type.deg.pow s).mul hb).d.eq_zero_of_dim fun y _ => ⟨s,hd y,by omega⟩
  have st := manifoldIntegral_stokes (τ.K (τ.form ^ s * b))
  rw [τ.d_K_closed cl,he,constant_of_closed x (τ.P_deg hb) (τ.d_harmonic (τ.P_mem b)),
    mul_smul_comm,mul_one,map_sub,sub_eq_zero,map_smul,smul_eq_mul] at st
  exact st

/-- A smooth metric shift whose trace is a bump minus its strictly positive
mean. Its negative trace outside the window is uniform. -/
theorem window_trace (hd : PureDim Y s) (τ : KForm Y) (x : Y) {U : Set Y} (hU : U ∈ 𝓝 x) :
    ∃ (u : Form Y) (a : ℝ) (f : Y → ℝ), u.HasDeg 0 ∧ bar u = u ∧ 0 < a ∧
      (∀ y, f y ≤ 1) ∧ (∀ y, y ∉ U → f y = 0) ∧
      ∀ y, ((τ.Λ (ddbar u)).value y).re = f y - a := by
  obtain ⟨f,hf,ht,_,hb,he⟩ := HasBump.exists_bump hU
  have hs : SmoothOn (fun y => (f y : ℂ)) (⊤ : Opens Y) := fun y _ => (hf y).ofReal
  let b : Form Y := ofFun (fun y => (f y : ℂ)) hs
  have db : b.HasDeg 0 := hasDeg_ofFun hs
  have hr : bar b = b := by
    apply db.bar.ext db
    intro y hy
    rw [value_bar,show b.value y = (f y : ℂ) from value_ofFun hy,Complex.conj_ofReal]
  have eq {n : ℕ} (e : Analytic.Chart Y (Cn n)) (z : Cn n) (hz : z ∈ e.target) :
      (τ.form ^ s * b).eval e.symm z = (f (e.symm z) : ℂ) • τ.form.eval e.symm z ^ s := by
    rw [Form.eval_mul,Form.eval_pow _ _ (tests_chart e hz),
      show b.eval e.symm z = algebraMap ℂ _ (f (e.symm z) : ℂ) from eval_ofFun (tests_chart e hz),
      Algebra.smul_def, Algebra.commutes]
  have hp {n : ℕ} (e : Analytic.Chart Y (Cn n)) {m : ℕ} (B : Basis (Fin m) ℝ (Cn n))
      (hB : Paired B) (z : Cn n) (hz : z ∈ e.target) :
      0 < Analytic.Ext.eval B (τ.form.eval e.symm z ^ s) := by
    have q := (τ.positive e hz).eval_pow_pos B hB
    rwa [(cn_dim n).trans (pure_n hd e hz).symm] at q
  have pos : 0 < manifoldIntegral (τ.form ^ s * b) := by
    apply manifoldIntegral_pos _ _ x
    · intro n e m B hB hx
      rw [eq e _ (e.map_source hx),e.left_inv hx,show f x = 1 from he.self_of_nhds,
        Complex.ofReal_one,one_smul]
      exact hp e B hB _ (e.map_source hx)
    · intro n e m B hB z hz
      rw [eq e z hz,map_smul,smul_eq_mul]
      exact mul_nonneg (Complex.nonneg_iff.mpr ⟨(hb _).1,rfl⟩) (hp e B hB z hz).le
  have vol : 0 < manifoldIntegral (τ.form ^ s) := by
    refine manifoldIntegral_pos _ ?_ x ?_
    · intro n e m B hB z hz
      rw [Form.eval_pow _ _ (tests_chart e hz)]
      exact (hp e B hB z hz).le
    · intro n e m B hB hx
      rw [Form.eval_pow _ _ (tests_chart e (e.map_source hx))]
      exact hp e B hB _ (e.map_source hx)
  obtain ⟨u,du,ru,eu⟩ := poisson_trace τ db hr
  refine ⟨u,((τ.P b).value x).re,f,du,ru,?_,fun y => (hb y).2,
    fun y hy => notMem_tsupport_iff_eventuallyEq.mp (mt (@ht y) hy) |>.self_of_nhds,?_⟩
  · have q := (Complex.pos_iff.mp pos).1
    rw [top_average hd τ x db,Complex.mul_re,← (Complex.pos_iff.mp vol).2,mul_zero,sub_zero] at q
    exact pos_of_mul_pos_left q (Complex.pos_iff.mp vol).1.le
  · intro y
    rw [eu,constant_of_closed x (τ.P_deg db) (τ.d_harmonic (τ.P_mem b)),value_sub,
      value_smul,value_one (show y ∈ (⊤ : Opens Y) from trivial),mul_one,
      show b.value y = (f y : ℂ) from value_ofFun trivial,Complex.sub_re,Complex.ofReal_re,
      value_smul,value_one (show x ∈ (⊤ : Opens Y) from trivial),mul_one]

omit [PreconnectedSpace Y] in
/-- Harmonic replacement uses the `ddbar` lemma only for a genuine metric.
It does not presume that the marked metric is smooth. -/
theorem hasMetric_projection (τ : KForm Y) {L : HolLine Y} (hm : (frames L).HasMetric ξ) :
    (frames L).HasMetric (τ.P ξ) := by
  have c := hm.choose_spec.curvature
  have hc : Curvature (τ.P ξ) := ⟨τ.d_harmonic (τ.P_mem _),
    ⟨τ.P_deg c.type.deg,τ.P_hdeg c.type.hdeg⟩, by rw [← τ.P_bar,c.real]⟩
  obtain ⟨u,hu,ru,eu⟩ := ddbar_exact τ (hc.sub c)
    ⟨-τ.K ξ,by rw [map_neg,τ.d_K_closed c.closed,neg_sub]⟩
  have h := hm.shift hu ru
  rwa [eu,add_sub_cancel] at h

theorem traceDegree_eq (hd : PureDim Y s) (τ : KForm Y) (x y : Y) (c : Curvature ξ) :
    traceDegree τ x ξ = ((τ.Λ (τ.P ξ)).value y).re := by
  have hc : Form.d (τ.Λ (τ.P ξ)) = 0 := by
    apply τ.d_harmonic
    rw [τ.mem_harmonic,τ.lap_Λ hd,τ.mem_harmonic.mp (τ.P_mem _),map_zero]
  have d0 : (τ.Λ (τ.P ξ)).HasDeg 0 := τ.Λ_deg (τ.P_deg c.type.deg)
  unfold traceDegree
  rw [constant_of_closed x d0 hc,value_smul,value_smul,
    value_one (show y ∈ (⊤ : Opens Y) from trivial),value_one (show x ∈ (⊤ : Opens Y) from trivial)]

omit [T2Space Y] [PreconnectedSpace Y] [CompactSpace Y] in
theorem trace_form (hd : PureDim Y s) (τ : KForm Y) : τ.Λ τ.form = (s : ℂ) • (1 : Form Y) := by
  have he := (τ.H_eq hd).mpr (hasDeg_one (X := Y) (U := ⊤))
  change τ.L (τ.Λ 1) - τ.Λ (τ.L 1) = _ at he
  rw [(τ.Λ_deg hasDeg_one).eq_zero_of_neg (by decide),map_zero,τ.L_apply,mul_one,
    Int.cast_zero,zero_sub,zero_sub,neg_smul,neg_inj] at he
  exact he

omit [T2Space Y] [PreconnectedSpace Y] [CompactSpace Y] in
private theorem trace_nonneg (τ : KForm Y) {n : ℕ} {e : Analytic.Chart Y (Cn n)}
    {z : Cn n} (hz : z ∈ e.target) (h : ∀ v, 0 ≤ (flat (ξ.eval e.symm z) v v).re) :
    0 ≤ ((τ.Λ ξ).value (e.symm z)).re := by
  rw [← Form.aug_eval _ (e.symm_regAt hz).smoothAt,τ.eval_Λ e hz,lower_def,map_smul,map_sum,
    smul_eq_mul,show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by push_cast; rfl,Complex.re_ofReal_mul,Complex.re_sum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => h _)

omit [T2Space Y] [PreconnectedSpace Y] [CompactSpace Y] in
theorem trace_bound (hd : PureDim Y s) (τ : KForm Y) {n : ℕ} {e : Analytic.Chart Y (Cn n)}
    {z : Cn n} (hz : z ∈ e.target) {r : ℝ}
    (h : ∀ v, r * (flat (τ.form.eval e.symm z) v v).re ≤ (flat (ξ.eval e.symm z) v v).re) :
    r * s ≤ ((τ.Λ ξ).value (e.symm z)).re := by
  have h' := trace_nonneg (ξ := ξ - (r : ℂ) • τ.form) τ hz (by
    intro v
    rw [eval_sub,eval_smul,flat_apply,map_sub,map_smul,Complex.sub_re,smul_eq_mul,
      Complex.re_ofReal_mul,sub_nonneg,← flat_apply,← flat_apply]
    exact h v)
  rw [map_sub,map_smul,trace_form hd,smul_smul,value_sub,value_smul,value_one (by trivial),
    mul_one,Complex.sub_re,Complex.re_ofReal_mul,Complex.natCast_re,sub_nonneg] at h'
  exact h'

/-- Shift an honest metric so its trace is a constant plus a prescribed
multiple of the mean-zero test function. -/
theorem shifted_trace (hd : PureDim Y s) (τ : KForm Y) (x : Y) {L : HolLine Y}
    (hm : (frames L).HasMetric ξ) {u : Form Y} (du : u.HasDeg 0) (ru : bar u = u) (r : ℝ) :
    ∃ ζ, (frames L).HasMetric ζ ∧ ∀ y, ((τ.Λ ζ).value y).re =
      traceDegree τ x ξ + r * ((τ.Λ (ddbar u)).value y).re := by
  have hr : bar ((r : ℂ) • u) = (r : ℂ) • u := by rw [bar_smul,ru,Complex.conj_ofReal]
  refine ⟨_,(hasMetric_projection τ hm).shift (du.smul _) hr,fun y => ?_⟩
  rw [ddbar_smul,map_add,map_smul,value_add,value_smul,Complex.add_re,Complex.re_ofReal_mul,
    traceDegree_eq hd τ x y hm.choose_spec.curvature]

set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 85000
private theorem flat_continuous {n : ℕ} :
    Continuous (fun z : Analytic.Ext (Cn n) × Cn n => (flat z.1 z.2 z.2).re) := by
  let D : Analytic.Ext (Cn n) →ₗ[ℝ] (Cn n →L[ℝ] Analytic.Cov (Cn n)) :=
    { toFun β := (flat β).toContinuousLinearMap
      map_add' _ _ := ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
        by simp [flat_apply]
      map_smul' r β := ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
        by simp [flat_apply] }
  exact Complex.continuous_re.comp (((D.toContinuousLinearMap.continuous.comp continuous_fst).clm_apply
    continuous_snd).clm_apply continuous_snd)

/-- A strict real Hessian at one point dominates a continuous background
form on a whole window, uniformly in *all* directions. -/
private theorem uniform_hessian {X : Type} [TopologicalSpace X] {n : ℕ} {x : X}
    {B : X → Analytic.Ext (Cn n)} {Q : X → Cn n → ℝ}
    (hb : ContinuousAt B x) (hq : ∀ v, ContinuousAt (fun y : X × Cn n => Q y.1 y.2) (x,v))
    (hs : ∀ y (r : ℝ) v, Q y (r • v) = r * (r * Q y v)) (hp : ∀ v, v ≠ 0 → 0 < Q x v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 x, ∀ v, ε * (flat (B y) v v).re ≤ Q y v := by
  have he : ∀ᶠ t : ℝ × X in 𝓝 (0,x), ∀ v ∈ Metric.sphere (0 : Cn n) 1,
      t.1 * (flat (B t.2) v v).re < Q t.2 v := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro v hv
    have ne : v ≠ 0 := by rintro rfl; simp at hv
    have c : ContinuousAt (fun z : (ℝ × X) × Cn n => z.1.2) ((0,x),v) :=
      (continuous_snd.comp continuous_fst).continuousAt
    have f : ContinuousAt (fun z : (ℝ × X) × Cn n => z.1.1 * (flat (B z.1.2) z.2 z.2).re)
        ((0,x),v) := (continuous_fst.comp continuous_fst).continuousAt.mul
      ((flat_continuous (n := n)).continuousAt.comp (f := fun z : (ℝ × X) × Cn n => (B z.1.2,z.2))
        ((hb.comp c).prodMk continuousAt_snd))
    have g : ContinuousAt (fun z : (ℝ × X) × Cn n => Q z.1.2 z.2) ((0,x),v) :=
      ContinuousAt.comp (g := fun y : X × Cn n => Q y.1 y.2)
        (f := fun z : (ℝ × X) × Cn n => (z.1.2,z.2)) (hq v) (c.prodMk continuousAt_snd)
    exact f.eventually_lt g (by simpa using hp v ne)
  rw [nhds_prod_eq] at he
  obtain ⟨ε,hε,h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (he.curry.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with y hy
  intro v
  by_cases hv : v = 0
  · have hz := hs y 0 v
    simp only [zero_smul,zero_mul] at hz
    simp [hv,hz]
  have pos := norm_pos_iff.mpr hv
  have m : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg pos.le,
      inv_mul_cancel₀ pos.ne']
  have t := hy _ m
  rw [map_smul (flat _),smul_apply,map_smul,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,hs,mul_left_comm ε,mul_left_comm ε] at t
  exact (le_of_mul_le_mul_left (le_of_mul_le_mul_left t.le (by positivity)) (by positivity))
end Deng.SmoothMetric
namespace SelectedFrame.GriffithsPatch
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open Scheme.IdealSheafData
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement
local notation "Tst" => W.T.holLine cxPt (boundaryLine W.edge)
local notation "imagePt" => (W.j.pt : P.O.ratPt → W.T.ratPt)
open ImmersedMetric Q478.Twelve.PolarizedDifferential
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 185000

private def realHess {n : ℕ} (a : Cn n → ℝ) (z v : Cn n) : ℝ :=
  (fderiv ℝ (fderiv ℝ a) z v v +
    fderiv ℝ (fderiv ℝ a) z (Complex.I • v) (Complex.I • v)) / 4 / Real.pi

private theorem realHess_smul {n : ℕ} (a : Cn n → ℝ) (z : Cn n) (r : ℝ) (v : Cn n) :
    realHess a z (r • v) = r * (r * realHess a z v) := by
  unfold realHess
  rw [smul_comm Complex.I r v]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

private theorem realHess_continuous {n : ℕ} {a : Cn n → ℝ} {z : Cn n}
    (hs : ContDiffAt ℝ ∞ a z) (v : Cn n) :
    ContinuousAt (fun w : Cn n × Cn n => realHess a w.1 w.2) (z,v) := by
  have hc := ((hs.fderiv_right (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hd (f : Cn n × Cn n → Cn n) (hf : ContinuousAt f (z,v)) :
      ContinuousAt (fun w => fderiv ℝ (fderiv ℝ a) w.1 (f w) (f w)) (z,v) :=
    ((hc.comp (f := fun z : Cn n × Cn n => z.1) continuousAt_fst).clm_apply hf).clm_apply hf
  have ha := hd Prod.snd continuousAt_snd
  have hb := hd (fun p => Complex.I • p.2) ((continuous_const (y := Complex.I)).smul (continuous_snd (X := Cn n) (Y := Cn n))).continuousAt
  unfold realHess
  exact ((ha.add hb).div_const 4).div_const Real.pi

private theorem patchSmooth {x : P.O.ratPt} {I : 𝓘} (hi : x ∈ I.domain h) :
    SmoothAt (fun z => -Real.log (I.metric h z)) x :=
  (smooth_pluckerWeight (I.in_graph h hi)).comp (I.D.hol_flags h (I.in_sheet h hi)).smoothAt
private theorem graphHess {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n))
    {x : P.O.ratPt} (hc : x ∈ c.source) {I : 𝓘} (hi : x ∈ I.domain h) (v : Cn n) :
    graphDiagonal h c x v = realHess (fun z => -Real.log (I.metric h (c.symm z))) (c x) v := by
  have hi' : c.symm (c x) ∈ I.domain h := by rwa [c.left_inv hc]
  have hs : ContDiffAt ℝ ∞ (fun z => -Real.log (I.metric h (c.symm z))) (c x) :=
    ((patchSmooth h hi').comp (c.symm_regAt (c.map_source hc)).smoothAt).contDiffAt
  rw [realHess,hessian_of_levi_limit (hs.of_le (by simp)) v
    (I.metric_levi_limit h c (c.map_source hc) hi' v)]
  rfl
private theorem graphNonneg {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n))
    (x : P.O.ratPt) (v : Cn n) : 0 ≤ graphDiagonal h c x v :=
  div_nonneg (((levi_semipositive F P.wholeRefinement h _).2 _).1) Real.pi_pos.le

private theorem graphPositive {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n))
    {x : P.O.ratPt} (hc : x ∈ c.source) (hr : ImmersedMetric.Regular (levi F P.wholeRefinement h x))
    {v : Cn n} (hv : v ≠ 0) : 0 < graphDiagonal h c x v := by
  have hr' : ImmersedMetric.Regular (levi F P.wholeRefinement h (c.symm (c x))) := by
    rwa [c.left_inv hc]
  apply div_pos (hr'.pos _ _) Real.pi_pos
  have hinj := (c.symm.holIsoAt (c.map_source hc)).bijective_dHol.1.comp
    (tgModel (c x)).symm.injective
  exact fun e => hv (hinj (by simpa only [Function.comp_apply,map_zero] using e))

/-- One window with a quantitative lower bound in every chart direction.
Both the window and its lower bound are independent of the tensor degree. -/
theorem graph_window (τ : KForm W.T.ratPt) {s : ℕ} (hd : PureDim W.T.ratPt s) :
    ∃ (p : W.T.ratPt) (U : Set W.T.ratPt) (ε : ℝ), U ∈ 𝓝 p ∧ 0 < ε ∧
      ∀ y : P.O.ratPt, imagePt y ∈ U →
        ∃ (j : Analytic.Chart P.O.ratPt W.T.ratPt) (c : Analytic.Chart P.O.ratPt (Cn s)),
          y ∈ j.source ∧ ⇑j = W.j.pt ∧ y ∈ c.source ∧ ∀ v,
          ε * (flat (τ.form.eval (j.symm.trans c).symm (c y)) v v).re ≤ graphDiagonal h c y v := by
  obtain ⟨q⟩ := MetricCocycle.exists_off W.snc
  have : Nonempty P.wholeRefinement.patch.O.ratPt := ⟨W.inside q⟩
  obtain ⟨x,hr⟩ := (levi_regular_open_dense F P.wholeRefinement h).2.nonempty
  obtain ⟨j,hj,ej,-⟩ := (W.j.holIsoAt_pt x).exists_chart_subset Filter.univ_mem
  obtain ⟨c,hc⟩ := (W.j.holIsoAt_pt x).hasDim_iff.mpr (hd _)
  obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
  let a := fun z => -Real.log (I.metric h (c.symm z))
  have hi' : c.symm (c x) ∈ I.domain h := by rwa [c.left_inv hc]
  have hs : ContDiffAt ℝ ∞ a (c x) :=
    ((patchSmooth h hi').comp (c.symm_regAt (c.map_source hc)).smoothAt).contDiffAt
  let e := j.symm.trans c
  have hz : c x ∈ e.target := ⟨c.map_source hc,show c.symm (c x) ∈ j.source by rwa [c.left_inv hc]⟩
  have ht : Tests ⊤ e.symm (c x) := ⟨(e.symm_regAt hz).smoothAt,trivial⟩
  obtain ⟨ε,hε,hb⟩ := uniform_hessian (B := τ.form.eval e.symm) (Q := realHess a)
    (τ.form.smoothAt_eval ht).continuousAt (realHess_continuous hs) (realHess_smul a)
    (fun v hv => (graphPositive h c hc hr hv).trans_eq (graphHess h c hc hi v))
  let D := {y | y ∈ j.source ∧ y ∈ c.source ∧ ∀ v,
    ε * (flat (τ.form.eval e.symm (c y)) v v).re ≤ graphDiagonal h c y v}
  have hn : D ∈ 𝓝 x := by
    filter_upwards [j.open_source.eventually_mem hj,c.open_source.eventually_mem hc,
      (I.isOpen_domain h).eventually_mem hi,(c.regAt hc).continuousAt.eventually hb] with y h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,fun v => (h₄ v).trans_eq (graphHess h c h₂ h₃ v).symm⟩
  have emb := W.j.isOpenEmbedding_pt cxPt
  refine ⟨imagePt x,imagePt '' D,ε,emb.image_mem_nhds.mpr hn,hε,?_⟩
  rintro y ⟨z,hz,he⟩
  obtain rfl := emb.injective he
  exact ⟨j,c,hz.1,ej,hz.2⟩

variable {s : ℕ} {m : ℕ} {A : W.T.X.Line} {ξ : Form W.T.ratPt}

private theorem contact_trace (hd : PureDim W.T.ratPt s) (τ : KForm W.T.ratPt)
    (ha : BasePower h W m A) (hm : (frames (W.T.holLine cxPt A * Tst)).HasMetric ξ)
    (g : W.T.ratPt → ℝ)
    (hb : ∀ y : P.O.ratPt, ∃ (j : Analytic.Chart P.O.ratPt W.T.ratPt)
      (c : Analytic.Chart P.O.ratPt (Cn s)), y ∈ j.source ∧ ⇑j = W.j.pt ∧ y ∈ c.source ∧
        ∀ v, g (imagePt y) * (flat (τ.form.eval (j.symm.trans c).symm (c y)) v v).re ≤
          graphDiagonal h c y v) :
    ∃ y : W.T.ratPt, (m : ℝ) * g y * s ≤ ((τ.Λ ξ).value y).re := by
  obtain ⟨x,hx⟩ := ha.contact_curvature h W hm
  obtain ⟨j,c,hj,ej,hc,hb⟩ := hb x
  let e := j.symm.trans c
  have hz : c x ∈ e.target := ⟨c.map_source hc,show c.symm (c x) ∈ j.source by rwa [c.left_inv hc]⟩
  have hy : e.symm (c x) = imagePt x := by
    change j (c.symm (c x)) = _; rw [c.left_inv hc,ej]
  refine ⟨e.symm (c x),trace_bound hd τ hz (fun v => ?_)⟩
  rw [hy,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hb v) (Nat.cast_nonneg _)).trans (hx j hj ej c hc v)

attribute [local instance] IsProjective.isProper in
/-- A strictly positive *linear* trace bound on the actual degree-`m` line
plus a single reduced boundary, uniform in the line and in the chosen test
metric. No sign on the smooth metric is required. -/
theorem trace_slope_boundary (hd : PureDim W.T.ratPt s) (hs : 0 < s)
    (τ : KForm W.T.ratPt) (x : W.T.ratPt) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (A : W.T.X.Line), BasePower h W m A →
      ∀ ξ, (frames (W.T.holLine cxPt A * Tst)).HasMetric ξ →
        (m : ℝ) * c ≤ traceDegree τ x ξ := by
  let : PreconnectedSpace W.T.ratPt := (W.T.preconnected_complex_pt_iff cxPt).mpr inferInstance
  obtain ⟨p,U,ε,hU,hε,hb⟩ := graph_window h W τ hd
  obtain ⟨u,a,g,du,ru,ha,hg,ho,he⟩ := window_trace hd τ p hU
  refine ⟨ε * s * a,by positivity,fun m A hA ξ hm => ?_⟩
  obtain ⟨ζ,hζ,ht⟩ := shifted_trace hd τ x hm du ru ((m : ℝ) * ε * s)
  have b : ∀ y : P.O.ratPt, ∃ (j : Analytic.Chart P.O.ratPt W.T.ratPt)
      (c : Analytic.Chart P.O.ratPt (Cn s)), y ∈ j.source ∧ ⇑j = W.j.pt ∧ y ∈ c.source ∧
        ∀ v, (ε * g (imagePt y)) * (flat (τ.form.eval (j.symm.trans c).symm (c y)) v v).re ≤
          graphDiagonal h c y v := by
    intro y
    by_cases hy : imagePt y ∈ U
    · obtain ⟨j,c,hj,ej,hc,hl⟩ := hb y hy
      refine ⟨j,c,hj,ej,hc,fun v => ?_⟩
      have hz : c y ∈ (j.symm.trans c).target :=
        ⟨c.map_source hc,show c.symm (c y) ∈ j.source by rwa [c.left_inv hc]⟩
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le (hg _)) ?_).trans (hl v)
      by_cases hv : v = 0
      · simp [hv]
      exact (posCone_of (τ.positive _ hz) v hv).le
    · obtain ⟨j,hj,ej,-⟩ := (W.j.holIsoAt_pt y).exists_chart_subset Filter.univ_mem
      obtain ⟨c,hc⟩ := (W.j.holIsoAt_pt y).hasDim_iff.mpr (hd _)
      refine ⟨j,c,hj,ej,hc,fun v => ?_⟩
      rw [ho _ hy,mul_zero,zero_mul]
      exact graphNonneg h c y v
  obtain ⟨y,hy⟩ := contact_trace h W hd τ hA hζ (fun y => ε * g y) b
  rw [ht,he] at hy
  linarith

attribute [local instance] IsProjective.isProper in
/-- Removing the fixed twist costs only a constant. Every sufficiently
high prolongation has positive trace growing at least linearly, in every
fixed Kähler class. This conclusion itself does not use `BaseEstimate`. -/
theorem eventual_trace_slope (hd : PureDim W.T.ratPt s) (hs : 0 < s)
    (τ : KForm W.T.ratPt) (x : W.T.ratPt) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ A : W.T.X.Line, BasePower h W m A →
      ∀ ξ, (frames (W.T.holLine cxPt A)).HasMetric ξ →
        (m : ℝ) * c < traceDegree τ x ξ := by
  obtain ⟨c,hc,ht⟩ := trace_slope_boundary h W hd hs τ x
  obtain ⟨δ,_,hδ⟩ := (frames Tst).metric
  have hhalf : 0 < c / 2 := by positivity
  refine ⟨c/2,hhalf,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (traceDegree τ x δ / (c/2)))] with m hm
  intro A hA ξ hξ
  have hq := (div_lt_iff₀ hhalf).mp hm
  have ht' := ht m A hA _ (metric_mul hξ hδ)
  rw [show traceDegree τ x (ξ + δ) = traceDegree τ x ξ + traceDegree τ x δ by
    simp only [traceDegree,map_add,Form.value_add,Complex.add_re]] at ht'
  linarith

end SelectedFrame.GriffithsPatch

namespace Deng.SmoothMetric
open Analytic.Form TopologicalSpace
open scoped ComplexOrder
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
  [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] {ξ : Form Y} {s : ℕ}

omit [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] in
private theorem lower_identity (hd : PureDim Y s) (τ : KForm Y) (hξ : ξ.HasDeg 2) (k : ℕ) :
    (τ.L ^ (k+1)) (τ.Λ ξ) = τ.Λ ((τ.L ^ (k+1)) ξ) +
      (((k:ℂ)+1) * ((k:ℂ)+2-s)) • (τ.L ^ k) ξ := by
  have h (i : ℕ) : τ.L (τ.Λ ((τ.L ^ i) ξ)) = τ.Λ ((τ.L ^ (i+1)) ξ) +
      (2*(i:ℂ)+2-s) • (τ.L ^ i) ξ := by
    have dg : ((τ.L ^ i) ξ).HasDeg (i * (1+1:ℤ) + 2) := by
      rw [τ.L_pow]; exact (τ.type.deg.pow i).mul hξ
    have he := (τ.H_eq hd).mpr dg
    change τ.L (τ.Λ ((τ.L ^ i) ξ)) - τ.Λ (τ.L ((τ.L ^ i) ξ)) = _ at he
    rw [sub_eq_iff_eq_add',show τ.L ((τ.L ^ i) ξ) = (τ.L ^ (i+1)) ξ by
      rw [pow_succ',Module.End.mul_apply]] at he
    push_cast at he
    convert he using 3
    ring
  induction k with
  | zero => simpa using h 0
  | succ k ih =>
    rw [pow_succ' τ.L (k+1),Module.End.mul_apply,ih,map_add,map_smul,h (k+1),
      show τ.L ((τ.L ^ k) ξ) = (τ.L ^ (k+1)) ξ by rw [pow_succ',Module.End.mul_apply],
      add_assoc,← add_smul]
    push_cast
    rw [← pow_succ' τ.L (k+1)]
    congr 2
    ring

omit [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] in
/-- Pointwise Lefschetz identity for an arbitrary two-form, without assuming
that it is a power of a single polarization. -/
theorem trace_top (hd : PureDim Y (s+1)) (τ : KForm Y) (hξ : ξ.HasDeg 2) :
    τ.form ^ (s+1) * τ.Λ ξ = ((s:ℂ)+1) • (τ.form ^ s * ξ) := by
  have hz : τ.form ^ (s+1) * ξ = 0 :=
    ((τ.type.deg.pow _).mul hξ).eq_zero_of_dim fun y _ => ⟨_,hd y,by omega⟩
  have he := lower_identity hd τ hξ s
  rw [τ.L_pow,τ.L_pow,τ.L_pow,hz,map_zero,zero_add,Nat.cast_succ,
    show (s:ℂ)+2-(s+1) = 1 by ring,mul_one] at he
  exact he

/-- `traceDegree` is the mixed curvature integral, normalized by the
Kähler volume and multiplied by the dimension. No algebraic comparison
or self-intersection formula is assumed. -/
theorem trace_mixed (hd : PureDim Y (s+1)) (τ : KForm Y) (x : Y) (c : Curvature ξ) :
    traceDegree τ x ξ * (manifoldIntegral (τ.form ^ (s+1))).re =
      ((s:ℝ)+1) * (manifoldIntegral (τ.form ^ s * ξ)).re := by
  have pr (i : ℕ) : τ.P (τ.form ^ i * ξ) = τ.form ^ i * τ.P ξ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc,mul_assoc,← τ.L_apply,τ.P_comm _ τ.lap_L,ih,τ.L_apply]
  have cl : Form.d (τ.form ^ s * ξ) = 0 :=
    ((τ.type.deg.pow s).mul c.type.deg).d.eq_zero_of_dim fun y _ => ⟨_,hd y,by omega⟩
  have st := manifoldIntegral_stokes (τ.K (τ.form ^ s * ξ))
  rw [τ.d_K_closed cl,pr,map_sub,sub_eq_zero] at st
  have d0 : (τ.Λ (τ.P ξ)).HasDeg 0 := τ.Λ_deg (τ.P_deg c.type.deg)
  have hc : Form.d (τ.Λ (τ.P ξ)) = 0 := by
    apply τ.d_harmonic
    rw [τ.mem_harmonic,τ.lap_Λ hd,τ.mem_harmonic.mp (τ.P_mem _),map_zero]
  have htop := trace_top hd τ (show (τ.P ξ).HasDeg 2 from τ.P_deg c.type.deg)
  rw [constant_of_closed x d0 hc,mul_smul_comm,mul_one] at htop
  have e := congrArg manifoldIntegral htop
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← st] at e
  have er := congrArg Complex.re e
  have hv := Complex.conj_eq_iff_im.mp (show (starRingEnd ℂ) (manifoldIntegral
      (τ.form ^ (s+1))) = _ by rw [← manifoldIntegral_bar,map_pow,τ.real])
  rw [Complex.mul_re,hv,mul_zero,sub_zero,Complex.mul_re,Complex.add_re,Complex.natCast_re,
    Complex.one_re,Complex.add_im,Complex.natCast_im,Complex.one_im,zero_add,zero_mul,sub_zero] at er
  exact er

/-- Harmonic forms of bidegree `(1,1)`, not the full space of real
two-forms and not a condition on the marking. -/
def harmonic11 (τ : KForm Y) : Submodule ℂ (Form Y) := τ.harmonic ⊓ Form.bipiece 1 1

omit [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] in
private theorem form_ne (hd : PureDim Y s) (hs : 0 < s) (τ : KForm Y) (x : Y) : τ.form ≠ 0 := by
  intro hz
  have he := trace_form hd τ
  rw [hz,map_zero] at he
  have h := congrArg (fun β : Form Y => β.value x) he
  simp only [value_zero,value_smul,value_one (show x ∈ (⊤ : Opens Y) from trivial),mul_one] at h
  exact (Nat.cast_ne_zero.mpr hs.ne' : (s:ℂ) ≠ 0) h.symm

omit [CManifold Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] in
private theorem proportional_of_rankOne {D : Submodule ℂ (Form Y)} [FiniteDimensional ℂ D]
    (hr : finrank ℂ D ≤ 1) {ω : Form Y} (hω : ω ∈ D) (hn : ω ≠ 0) (hξ : ξ ∈ D) :
    ∃ a : ℂ, ξ = a • ω := by
  let w : D := ⟨ω,hω⟩
  let z : D := ⟨ξ,hξ⟩
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hr
  obtain ⟨a,ha⟩ := hv w
  obtain ⟨b,hb⟩ := hv z
  have hn' : a ≠ 0 := by
    intro h
    rw [h,zero_smul] at ha
    exact hn (congrArg Subtype.val ha.symm)
  have he : z = (b / a) • w := by rw [← ha,← hb,smul_smul,div_mul_cancel₀ _ hn']
  exact ⟨_,congrArg Subtype.val he⟩

omit [PreconnectedSpace Y] in
theorem projected_scalar (hd : PureDim Y s) (hs : 0 < s) (τ : KForm Y) (x : Y)
    (hr : finrank ℂ (harmonic11 τ) ≤ 1) (c : Curvature ξ) :
    ∃ a : ℂ, τ.P ξ = a • τ.form := by
  let : FiniteDimensional ℂ (harmonic11 τ) :=
    Submodule.finiteDimensional_of_le (S₂ := τ.harmonic) inf_le_left
  exact proportional_of_rankOne hr ⟨τ.harmonic_form,τ.type⟩ (form_ne hd hs τ x)
    ⟨τ.P_mem _,τ.P_deg c.type.deg,τ.P_hdeg c.type.hdeg⟩

omit [PreconnectedSpace Y] in
/-- Changing the reference metric used to represent a closed class does
not change its projection for a second Kähler metric. -/
theorem project_twice (σ τ : KForm Y) (hc : Form.d ξ = 0) : σ.P (τ.P ξ) = σ.P ξ := by
  have he := σ.P_d (τ.K ξ)
  rw [τ.d_K_closed hc,map_sub,sub_eq_zero] at he
  exact he.symm

section Algebraic
variable (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]
attribute [local instance] IsProjective.isProper

/-- Only classes coming from algebraic lines, represented in the harmonic
space for an arbitrary auxiliary metric. No identification with a Picard
number or Hodge conjecture is needed. -/
def algebraicSpan (τ : KForm X.ratPt) : Submodule ℂ (Form X.ratPt) :=
  Submodule.span ℂ {η | ∃ (A : X.X.Line) (ζ : Form X.ratPt),
    (frames (X.holLine cxPt A)).HasMetric ζ ∧ τ.P ζ = η}

theorem algebraicSpan_le (τ : KForm X.ratPt) : algebraicSpan X τ ≤ harmonic11 τ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,ζ,hζ,rfl⟩
  have c := hζ.choose_spec.curvature
  exact ⟨τ.P_mem _,τ.P_deg c.type.deg,τ.P_hdeg c.type.hdeg⟩

/-- The Kähler form used for positivity is allowed to be different from
that used to measure the dimension of the span. -/
theorem projected_algebraic_scalar (hd : PureDim X.ratPt s) (hs : 0 < s) (x : X.ratPt)
    (τ σ : KForm X.ratPt) (hr : finrank ℂ (algebraicSpan X τ) ≤ 1) {A B : X.X.Line}
    (hB : (frames (X.holLine cxPt B)).HasMetric σ.form) {ζ : Form X.ratPt}
    (hA : (frames (X.holLine cxPt A)).HasMetric ζ) : ∃ a : ℂ, σ.P ζ = a • σ.form := by
  let : FiniteDimensional ℂ (algebraicSpan X τ) :=
    Submodule.finiteDimensional_of_le (S₂ := τ.harmonic) ((algebraicSpan_le X τ).trans inf_le_left)
  have hσ := project_twice σ τ σ.closed
  rw [σ.P_self σ.harmonic_form] at hσ
  have hn : τ.P σ.form ≠ 0 := by
    intro he
    rw [he,map_zero] at hσ
    exact form_ne hd hs σ x hσ.symm
  have hm {C : X.X.Line} {η : Form X.ratPt} (h : (frames (X.holLine cxPt C)).HasMetric η) :
      τ.P η ∈ algebraicSpan X τ := Submodule.subset_span ⟨C,η,h,rfl⟩
  obtain ⟨a,ha⟩ := proportional_of_rankOne hr (hm hB) hn (hm hA)
  refine ⟨a,?_⟩
  rw [← project_twice σ τ hA.choose_spec.curvature.closed,ha,map_smul,hσ]
end Algebraic

/-- The primitive part is invariant under adding an arbitrary real multiple
of the Kähler form. In particular its size says nothing about the sign or
size of the trace. -/
def primitivePart (τ : KForm Y) (x : Y) (ξ : Form Y) : Form Y :=
  τ.P ξ - ((traceDegree τ x ξ / (cdim x : ℝ) : ℝ) : ℂ) • τ.form

omit [PreconnectedSpace Y] in
theorem primitivePart_scalar (hd : PureDim Y s) (hs : 0 < s) (τ : KForm Y) (x : Y)
    (c : Curvature ξ) {a : ℂ} (he : τ.P ξ = a • τ.form) : primitivePart τ x ξ = 0 := by
  have ha : (a.re : ℂ) = a := by
    apply Complex.conj_eq_iff_re.mp
    apply smul_left_injective ℂ (form_ne hd hs τ x)
    change (starRingEnd ℂ) a • τ.form = a • τ.form
    calc
      _ = bar (a • τ.form) := by rw [Form.bar_smul,τ.real]
      _ = _ := by rw [← he,← τ.P_bar,c.real]
  have e : traceDegree τ x ξ = a.re * s := by
    rw [traceDegree,he,map_smul,trace_form hd,smul_smul,value_smul,value_one (by trivial),
      mul_one,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero]
  rw [primitivePart,e,hasDim_iff.mp (hd x),mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hs.ne'),
    ha,he,sub_self]

omit [PreconnectedSpace Y] in
theorem strict_of_primitive (τ : KForm Y) (x : Y) {L : HolLine Y}
    (hm : (frames L).HasMetric ξ) {b : ℝ}
    (hp : Semipositive (primitivePart τ x ξ + (b : ℂ) • τ.form))
    (ht : b < traceDegree τ x ξ / (cdim x : ℝ)) : Strict (τ.P ξ) := by
  apply strict_of_cover (hasMetric_projection τ hm).choose_spec.curvature
  intro y
  obtain ⟨n,e,hy⟩ := CManifold.exists_dim y
  refine ⟨n,e,hy,fun v hv => ?_⟩
  have h := add_pos_of_nonneg_of_pos (hp e (e y) (e.map_source hy) v hv)
    (posCone_of (((strict_kform τ).smul (sub_pos.mpr ht)) e (e y) (e.map_source hy)) v hv)
  have eq : τ.P ξ = (primitivePart τ x ξ + (b : ℂ) • τ.form) +
      (↑(traceDegree τ x ξ / (cdim x : ℝ) - b) : ℂ) • τ.form := by
    rw [primitivePart,Complex.ofReal_sub]; module
  rw [eq,eval_add,flat_apply,map_add,Complex.add_re,← flat_apply,← flat_apply]
  exact h

/-! ## The two mixed intersections and the primitive norm -/

/-- The trace taken out in `primitivePart` is exact, as an equality of
complex forms, not only at the level of real parts of integrals. -/
theorem primitivePart_lower (hd : PureDim Y s) (hs : 0 < s) (τ : KForm Y)
    (x : Y) (c : Curvature ξ) : τ.Λ (primitivePart τ x ξ) = 0 := by
  have dg : (τ.Λ (τ.P ξ)).HasDeg 0 := τ.Λ_deg (τ.P_deg c.type.deg)
  have cl : Form.d (τ.Λ (τ.P ξ)) = 0 := by
    apply τ.d_harmonic
    rw [τ.mem_harmonic,τ.lap_Λ hd,τ.mem_harmonic.mp (τ.P_mem _),map_zero]
  have hr : (traceDegree τ x ξ : ℂ) = (τ.Λ (τ.P ξ)).value x := by
    apply Complex.conj_eq_iff_re.mp
    rw [← value_bar,← τ.Λ_bar,← τ.P_bar,c.real]
  rw [primitivePart,map_sub,map_smul,trace_form hd,smul_smul,hasDim_iff.mp (hd x),
    Complex.ofReal_div,Complex.ofReal_natCast,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne'),
    hr,← constant_of_closed x dg cl,sub_self]

omit [PreconnectedSpace Y] in
private theorem primitive_curvature (τ : KForm Y) (x : Y) (c : Curvature ξ) :
    Curvature (primitivePart τ x ξ) := by
  have h : Curvature (τ.P ξ) := ⟨τ.d_harmonic (τ.P_mem _),
    ⟨τ.P_deg c.type.deg,τ.P_hdeg c.type.hdeg⟩,by rw [← τ.P_bar,c.real]⟩
  exact h.sub ((curvature_kform τ).smul _)

omit [PreconnectedSpace Y] in
/-- The degree-two primitive Hodge identity, with OAI's actual star
and sign conventions. No comparison with cycle degrees is built in. -/
theorem primitive_square (hd : PureDim Y (s+2)) (τ : KForm Y) (c : Curvature ξ)
    (hp : τ.Λ ξ = 0) :
    manifoldIntegral (τ.form ^ s * ξ ^ 2) = -(s.factorial : ℂ) * τ.metric ξ ξ := by
  have d2 : ξ.HasDeg 2 := c.type.deg
  have hw : τ.triple.h ξ = -(s:ℂ) • ξ := by
    change τ.H ξ = _
    rw [(τ.H_eq hd).mpr d2]
    push_cast
    congr 1; ring
  have he := τ.triple.weyl_of_lowest hw hp
  change τ.triple.weyl ξ = _ • (τ.L ^ s) ξ at he
  have hw' : weilForm.symm ξ = ξ := by
    apply weilForm.injective
    rw [LinearEquiv.apply_symm_apply,weilForm_eq,c.type.weil_eq,sub_self,zpow_zero,one_smul]
  have hf : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [τ.metric_apply,c.real,reverseForm_eq d2,show revCoeff 2 = -1 by norm_num [revCoeff],
    τ.S_eq,hw',he,τ.L_pow,smul_mul_assoc,mul_smul_comm,← mul_assoc,
    d2.comm_even (by decide) (τ.form ^ s),mul_assoc,← sq,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  field_simp

omit [PreconnectedSpace Y] in
private theorem mixed_project_right (τ : KForm Y) {α : Form Y} (ha : Form.d α = 0)
    (c : Curvature ξ) : manifoldIntegral (α * τ.P ξ) = manifoldIntegral (α * ξ) := by
  have h := manifoldIntegral_stokes (τ.K ξ * α)
  rw [d_mul,ha,mul_zero,add_zero,τ.d_K_closed c.closed,sub_mul,map_sub,sub_eq_zero,
    (show ξ.HasDeg 2 from c.type.deg).comm_even (by decide),
    (show (τ.P ξ).HasDeg 2 from τ.P_deg c.type.deg).comm_even (by decide)] at h
  exact h.symm

omit [PreconnectedSpace Y] in
private theorem square_projection (τ : KForm Y) (s : ℕ) (c : Curvature ξ) :
    manifoldIntegral (τ.form ^ s * (τ.P ξ) ^ 2) = manifoldIntegral (τ.form ^ s * ξ ^ 2) := by
  have cl (k : ℕ) : Form.d (τ.form ^ k) = 0 := by
    induction k with
    | zero => rw [pow_zero,d_one]
    | succ k ih => rw [pow_succ,d_mul,τ.closed,ih,mul_zero,zero_mul,zero_add]
  rw [sq,sq,← mul_assoc,← mul_assoc,mixed_project_right τ
    (by rw [d_mul,cl,τ.d_harmonic (τ.P_mem _),mul_zero,zero_mul,zero_add]) c,
    mul_assoc,(show (τ.P ξ).HasDeg 2 from τ.P_deg c.type.deg).comm_even (by decide) ξ,
    ← mul_assoc,mixed_project_right τ (by rw [d_mul,cl,c.closed,mul_zero,zero_mul,zero_add]) c]

/-- Hodge index with the error term measured by the primitive harmonic
norm. In particular the mixed square is computed on the *input* curvature. -/
theorem mixed_square (hd : PureDim Y (s+2)) (τ : KForm Y) (x : Y) (c : Curvature ξ) :
    (manifoldIntegral (τ.form ^ s * ξ ^ 2)).re =
      (traceDegree τ x ξ / (cdim x : ℝ)) ^ 2 * (manifoldIntegral (τ.form ^ (s+2))).re -
      (s.factorial : ℝ) * (τ.metric (primitivePart τ x ξ) (primitivePart τ x ξ)).re := by
  let β := primitivePart τ x ξ
  let u := traceDegree τ x ξ / (cdim x : ℝ)
  have hβ : Curvature β := primitive_curvature τ x c
  have hp : τ.Λ β = 0 := primitivePart_lower hd (by omega) τ x c
  have hz : τ.form ^ (s+1) * β = 0 := by
    have he := trace_top (s := s+1) hd τ (show β.HasDeg 2 from hβ.type.deg)
    rw [hp,mul_zero,eq_comm,smul_eq_zero] at he
    exact he.resolve_left (by exact_mod_cast (Nat.succ_ne_zero (s+1)))
  have e : τ.P ξ = β + (u:ℂ) • τ.form := (sub_add_cancel _ _).symm
  have ex : τ.form ^ s * (τ.P ξ) ^ 2 =
      τ.form ^ s * β ^ 2 + ((u:ℂ)^2) • τ.form ^ (s+2) := by
    rw [e,sq,add_mul,mul_add,mul_add,mul_add,mul_add,mul_add,
      mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
      (show β.HasDeg 2 from hβ.type.deg).comm_even (by decide) τ.form]
    simp only [mul_smul_comm,smul_smul,← mul_assoc,← pow_succ,hz,smul_zero,add_zero,zero_add,sq]
  rw [← square_projection τ s c,ex,map_add,primitive_square hd τ hβ hp,map_smul,
    smul_eq_mul,← Complex.ofReal_pow,Complex.add_re,Complex.re_ofReal_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_neg,Complex.re_ofReal_mul]
  change -(s.factorial : ℝ) * (τ.metric β β).re + u ^ 2 * _ = u ^ 2 * _ - _ * (τ.metric β β).re
  ring

omit [PreconnectedSpace Y] in
/-- On harmonic forms the integral norm controls positivity, by finite
basis expansion in each chart and compactness on the base. -/
theorem harmonic_radius (τ : KForm Y) :
    ∃ r : ℝ, 0 < r ∧ ∀ β ∈ τ.harmonic, (τ.metric β β).re < r →
      ∀ y, StrictAt (τ.form + β) y := by
  let := τ.normed
  let := τ.ips
  let B := Module.finBasis ℂ τ.harmonic
  have he : ∀ᶠ β : τ.harmonic in 𝓝 0, ∀ y ∈ Set.univ, StrictAt (τ.form + β.val) y := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    obtain ⟨n,e,hy⟩ := CManifold.exists_dim y
    have cont (α : Form Y) : ContinuousAt (fun t : τ.harmonic × Y =>
        α.eval e.symm (e t.2)) (0,y) :=
      by
        have h := (α.smoothAt_eval (tests_chart e (e.map_source hy))).continuousAt.comp
          (f := e) (e.continuousAt hy)
        exact h.comp (f := Prod.snd) (continuousAt_snd (p := ((0 : τ.harmonic),y)))
    have lin : ContinuousAt (fun t : τ.harmonic × Y => t.1.val.eval e.symm (e t.2)) (0,y) := by
      have eq (t : τ.harmonic × Y) : t.1.val.eval e.symm (e t.2) =
          ∑ i, B.repr t.1 i • (B i).val.eval e.symm (e t.2) := by
        have q := congrArg ((evalLinear ⊤ e.symm (e t.2)).comp τ.harmonic.subtype) (B.sum_repr t.1)
        simpa only [map_sum,map_smul,LinearMap.comp_apply,Submodule.subtype_apply,
          evalLinear_apply] using q.symm
      simp_rw [eq]
      apply tendsto_finsetSum
      intro i _
      have c : ContinuousAt (fun t : τ.harmonic × Y => B.repr t.1 i) (0,y) :=
        ((B.coord i).continuous_of_finiteDimensional.comp continuous_fst).continuousAt
      exact c.smul (cont _)
    have pos : PosCone (τ.form.eval e.symm (e y) + (0 : τ.harmonic).val.eval e.symm (e y)) := by
      rw [Submodule.coe_zero,Form.eval_zero,add_zero]
      exact posCone_of (strict_kform τ e _ (e.map_source hy))
    filter_upwards [continuousAt_snd.eventually (e.open_source.eventually_mem hy),
      ((cont τ.form).add lin).eventually (cone_nhds pos)] with z hz hp
    exact ⟨n,e,hz,by rw [eval_add]; exact hp⟩
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ε^2,by positivity,fun β hβ hb y => hs (y := ⟨β,hβ⟩) ?_ y trivial⟩
  rw [dist_zero_right]
  change ‖β‖ < ε
  have hb' : ‖β‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact hb
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hb'

omit [PreconnectedSpace Y] in
/-- Scaling the harmonic radius by the trace does not require a sign
bound on the chosen smooth representative of the line. -/
theorem harmonic_strict_radius (τ : KForm Y) (x : Y) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ : Form Y, Curvature ξ →
      0 < traceDegree τ x ξ / (cdim x : ℝ) →
      (τ.metric (primitivePart τ x ξ) (primitivePart τ x ξ)).re <
        r * (traceDegree τ x ξ / (cdim x : ℝ)) ^ 2 → Strict (τ.P ξ) := by
  obtain ⟨r,hr,he⟩ := harmonic_radius τ
  refine ⟨r,hr,fun ξ c hu hlt => ?_⟩
  let u := traceDegree τ x ξ / (cdim x : ℝ)
  let β := primitivePart τ x ξ
  have hβ : β ∈ τ.harmonic := τ.harmonic.sub_mem (τ.P_mem _) (τ.harmonic.smul_mem _ τ.harmonic_form)
  have hs : (τ.metric ((↑u⁻¹:ℂ) • β) ((↑u⁻¹:ℂ) • β)).re < r := by
    rw [LinearMap.map_smulₛₗ τ.metric,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_assoc,← sq,inv_pow,
      inv_mul_lt_iff₀ (pow_pos hu 2),mul_comm]
    exact hlt
  have pos : Strict (τ.form + (↑u⁻¹:ℂ) • β) := strict_of_cover
    ((curvature_kform τ).add ((primitive_curvature τ x c).smul _)) (he _ (τ.harmonic.smul_mem _ hβ) hs)
  have ht := pos.smul hu
  change Strict ((u:ℂ) • (τ.form + (↑u⁻¹:ℂ) • β)) at ht
  rw [smul_add,Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hu.ne'),
    show β = τ.P ξ - (u:ℂ) • τ.form from rfl,add_sub_cancel] at ht
  exact ht

omit [PreconnectedSpace Y] in
private theorem volume_pos (hd : PureDim Y s) (τ : KForm Y) (x : Y) :
    0 < (manifoldIntegral (τ.form ^ s)).re := by
  have t := strict_kform τ
  obtain ⟨e,he⟩ := hd x
  have q : Semipositive τ.form := fun _ g z hz v hv => (posCone_of (t g z hz) v hv).le
  exact (Complex.pos_iff.mp (integral_pow_pos_of_strictAt hd τ (curvature_kform τ) q
    (x := x) ⟨_,e,he,posCone_of (t e _ (e.map_source he))⟩)).1

private theorem mixed_first (hd : PureDim Y (s+1)) (τ : KForm Y) (x : Y) (c : Curvature ξ) :
    (manifoldIntegral (τ.form ^ s * ξ)).re =
      traceDegree τ x ξ / (cdim x : ℝ) * (manifoldIntegral (τ.form ^ (s+1))).re := by
  rw [hasDim_iff.mp (hd x),div_mul_eq_mul_div,eq_div_iff (by positivity),
    trace_mixed hd τ x c,Nat.cast_succ,mul_comm]

/-- `I₁² - V I₂` is a squared norm times a fixed positive factor.
The two mixed integrals have unnormalized powers, without factorials. -/
theorem mixed_defect (hd : PureDim Y (s+2)) (τ : KForm Y) (x : Y) (c : Curvature ξ) :
    (manifoldIntegral (τ.form ^ (s+1) * ξ)).re ^ 2 -
        (manifoldIntegral (τ.form ^ (s+2))).re * (manifoldIntegral (τ.form ^ s * ξ ^ 2)).re =
      (manifoldIntegral (τ.form ^ (s+2))).re * (s.factorial : ℝ) *
        (τ.metric (primitivePart τ x ξ) (primitivePart τ x ξ)).re := by
  rw [mixed_first (s := s+1) hd τ x c,mixed_square hd τ x c]
  ring

/-- A numerical test in arbitrary rank. The tolerance depends only on the
fixed Kähler background, not the line, power, or representative. -/
theorem strict_mixed_test (hd : PureDim Y (s+2)) (τ : KForm Y) (x : Y) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ξ : Form Y, Curvature ξ → 0 < traceDegree τ x ξ →
      (1 - δ) * (manifoldIntegral (τ.form ^ (s+1) * ξ)).re ^ 2 <
        (manifoldIntegral (τ.form ^ (s+2))).re * (manifoldIntegral (τ.form ^ s * ξ ^ 2)).re →
      Strict (τ.P ξ) := by
  obtain ⟨r,hr,he⟩ := harmonic_strict_radius τ x
  let V := (manifoldIntegral (τ.form ^ (s+2))).re
  have hv : 0 < V := volume_pos hd τ x
  have hf : 0 < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  let δ := min (1/2) (r * s.factorial / V)
  refine ⟨δ,by unfold δ; positivity,(min_le_left _ _).trans_lt (by norm_num),fun ξ c ht hlt => ?_⟩
  let u := traceDegree τ x ξ / (cdim x : ℝ)
  have hu : 0 < u := by unfold u; rw [hasDim_iff.mp (hd x)]; positivity
  apply he ξ c hu
  apply lt_of_mul_lt_mul_left _ (mul_pos hv hf).le
  rw [← mixed_defect hd τ x c]
  let I := (manifoldIntegral (τ.form ^ (s+1) * ξ)).re
  have hi : I = u * V := mixed_first (s := s+1) hd τ x c
  calc
    _ < δ * I ^ 2 := by change (1 - δ) * I ^ 2 < V * _ at hlt; unfold I V at *; linarith
    _ ≤ r * s.factorial / V * I ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    _ = V * (s.factorial : ℝ) * (r * u ^ 2) := by rw [hi]; field_simp

end Deng.SmoothMetric
namespace SelectedFrame.GriffithsPatch
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
variable {s : ℕ}
attribute [local instance] IsProjective.isProper

/-- A single tolerance is obtained *before* choosing a degree, a line,
or a metric. The bound tests only the primitive part of the harmonic
class and is insensitive to addition of any multiple of the polarization. -/
theorem eventual_ample_primitive (hd : PureDim W.T.ratPt s) (hs : 0 < s)
    (τ : KForm W.T.ratPt) (x : W.T.ratPt) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ A : W.T.X.Line, BasePower h W m A →
      ∀ ξ, (frames (W.T.holLine cxPt A)).HasMetric ξ →
        Semipositive (primitivePart τ x ξ + (↑((m : ℝ) * ε) : ℂ) • τ.form) → A.IsAmple := by
  obtain ⟨c,hc,ht⟩ := eventual_trace_slope h W hd hs τ x
  refine ⟨c / s,by positivity,?_⟩
  filter_upwards [ht] with m hm
  intro A ha ξ hξ hp
  apply ample_of_iso_strict W.T cxPt (.refl _) (hasMetric_projection τ hξ)
  apply strict_of_primitive τ x hξ hp
  rw [hasDim_iff.mp (hd x),← mul_div_assoc]
  exact div_lt_div_of_pos_right (hm A ha ξ hξ) (by positivity)

/-- Arbitrarily small one-sided *normalized primitive* error along
unbounded degrees suffices. Neither trace positivity nor any sign on the
original singular length beyond the Griffiths data is assumed. -/
theorem baseBig_of_sublinear_primitive (hd : PureDim W.T.ratPt s) (hs : 0 < s)
    (τ : KForm W.T.ratPt) (x : W.T.ratPt)
    (ho : ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ A : W.T.X.Line, BasePower h W m A ∧
      ∃ ξ, (frames (W.T.holLine cxPt A)).HasMetric ξ ∧
        Semipositive (primitivePart τ x ξ + (↑((m : ℝ) * ε) : ℂ) • τ.form)) : BaseBig h W := by
  obtain ⟨ε,hε,ht⟩ := eventual_ample_primitive h W hd hs τ x
  obtain ⟨m,⟨A,ha,ξ,hξ,hp⟩,hm,he⟩ := ((ho ε hε).and_eventually
    ((eventually_gt_atTop 0).and ht)).exists
  exact ⟨m,A,hm,ha,(he A ha ξ hξ hp).big⟩

/-- Only the individual prolongation's class must be on the polarization
line. The scalar may initially be complex, with no prescribed sign. -/
theorem eventual_ample_scalar (hd : PureDim W.T.ratPt s) (hs : 0 < s)
    (τ : KForm W.T.ratPt) (x : W.T.ratPt) :
    ∀ᶠ m : ℕ in atTop, ∀ A : W.T.X.Line, BasePower h W m A →
      ∀ ξ, (frames (W.T.holLine cxPt A)).HasMetric ξ →
        (∃ a : ℂ, τ.P ξ = a • τ.form) → A.IsAmple := by
  obtain ⟨ε,hε,ht⟩ := eventual_ample_primitive h W hd hs τ x
  filter_upwards [ht,eventually_gt_atTop 0] with m hm hm'
  rintro A ha ξ hξ ⟨a,he⟩
  apply hm A ha ξ hξ
  rw [primitivePart_scalar hd hs τ x hξ.choose_spec.curvature he,zero_add]
  have hp := (strict_kform τ).smul (show 0 < (m : ℝ) * ε by positivity)
  exact fun _ e z hz v hv => (posCone_of (hp e z hz) v hv).le

/-- The rank hypothesis concerns the base only. This gives ampleness in
all large degrees, not merely a statement about a limiting numerical class. -/
theorem eventual_ample_rankOne (hd : PureDim W.T.ratPt s) (hs : 0 < s)
    (τ : KForm W.T.ratPt) (hr : finrank ℂ (harmonic11 τ) ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ∀ A : W.T.X.Line, BasePower h W m A → A.IsAmple := by
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  filter_upwards [eventual_ample_scalar h W hd hs τ p.val] with m hm
  intro A ha
  obtain ⟨ξ,c,hξ⟩ := (frames (W.T.holLine cxPt A)).metric
  exact hm A ha ξ hξ (projected_scalar hd hs τ p.val hr c)

/-- Use a projective embedding only after choosing the metric `τ` in
which the algebraic span is computed. This does not constrain any other
harmonic `(1,1)` classes. -/
theorem eventual_ample_algebraicRankOne (hd : PureDim W.T.ratPt s) (hs : 0 < s)
    (τ : KForm W.T.ratPt) (hr : finrank ℂ (algebraicSpan W.T τ) ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ∀ A : W.T.X.Line, BasePower h W m A → A.IsAmple := by
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := W.T.π)
  obtain ⟨ω,hω⟩ := FS.reference (ι := ι)
  let σ := kform W.T cxPt i ω
  obtain ⟨_,hB⟩ := FS_properties W.T cxPt i hω
  filter_upwards [eventual_ample_scalar h W hd hs σ p.val] with m hm
  intro A ha
  obtain ⟨ξ,_,hξ⟩ := (frames (W.T.holLine cxPt A)).metric
  exact hm A ha ξ hξ (projected_algebraic_scalar W.T hd hs p.val τ σ hr hB hξ)

/-- No extra curvature condition on the extension. In dimension zero the
chart positivity condition is empty; in positive dimension we use the
linear trace bound and the dimension of the algebraic span. -/
theorem baseBig_of_algebraicRankOne (hg : BaseEstimate h W) (τ : KForm W.T.ratPt)
    (hr : finrank ℂ (algebraicSpan W.T τ) ≤ 1) : BaseBig h W := by
  obtain ⟨N,hN,-⟩ := baseFamily h W hg
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  let : PreconnectedSpace W.T.ratPt := (W.T.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := W.T.ratPt))).mpr cdim_eventually
  have hd : PureDim W.T.ratPt (cdim p.val) := fun y => hasDim_iff.mpr
    (loc.apply_eq_of_preconnectedSpace y p.val)
  by_cases hs : 0 < cdim p.val
  · obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop 0).and (eventual_ample_algebraicRankOne h W hd hs τ hr)).exists
    exact ⟨m,N m,hm,hN m,(he _ (hN m)).big⟩
  · have eq := Nat.eq_zero_of_not_pos hs
    rw [eq] at hd
    obtain ⟨ξ,c,hξ⟩ := (frames (W.T.holLine cxPt (N 1))).metric
    refine ⟨1,N 1,one_pos,hN 1,big_of_strict W.T cxPt hξ (strict_of_cover c ?_)⟩
    intro x
    obtain ⟨e,hx⟩ := hd x
    exact ⟨0,e,hx,fun v hv => False.elim (hv (Subsingleton.elim _ _))⟩

theorem baseBig_of_rankOne (hg : BaseEstimate h W) (τ : KForm W.T.ratPt)
    (hr : finrank ℂ (harmonic11 τ) ≤ 1) : BaseBig h W := by
  let : FiniteDimensional ℂ (harmonic11 τ) :=
    Submodule.finiteDimensional_of_le (S₂ := τ.harmonic) inf_le_left
  exact baseBig_of_algebraicRankOne h W hg τ
    ((Submodule.finrank_mono (algebraicSpan_le W.T τ)).trans hr)

/-- One actual family works for *every* Kähler class. The slope and the
threshold may depend on the class, not on the choice of comparison metric.
This is a mixed curvature integral, not a top self-intersection. -/
theorem baseEstimate_mixed_growth (hg : BaseEstimate h W) (hd : PureDim W.T.ratPt (s+1)) :
    ∃ N : ℕ → W.T.X.Line, (∀ m, BasePower h W m (N m)) ∧ ∀ τ : KForm W.T.ratPt,
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ ξ,
        (frames (W.T.holLine cxPt (N m))).HasMetric ξ →
          (m : ℝ) * c < (manifoldIntegral (τ.form ^ s * ξ)).re := by
  obtain ⟨N,hN,-⟩ := baseFamily h W hg
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  let : PreconnectedSpace W.T.ratPt := (W.T.preconnected_complex_pt_iff cxPt).mpr inferInstance
  refine ⟨N,hN,fun τ => ?_⟩
  obtain ⟨a,ha,ht⟩ := eventual_trace_slope h W hd (Nat.succ_pos _) τ p.val
  have hv := Deng.SmoothMetric.volume_pos hd τ p.val
  refine ⟨a * (manifoldIntegral (τ.form ^ (s+1))).re / ((s:ℝ)+1),by positivity,?_⟩
  filter_upwards [ht] with m hm
  intro ξ hξ
  have hl := mul_lt_mul_of_pos_right (hm _ (hN m) ξ hξ) hv
  rw [trace_mixed hd τ p.val hξ.choose_spec.curvature] at hl
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),← mul_assoc,mul_comm _ ((s:ℝ)+1)]
  exact hl

/-- In any rank and dimension at least two, a single numerical test on
any sufficiently high marked power suffices. Positivity of the first mixed
degree is a conclusion of the contact argument, not part of this test. -/
theorem eventual_ample_mixed (hd : PureDim W.T.ratPt (s+2)) (τ : KForm W.T.ratPt) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ A : W.T.X.Line, BasePower h W m A →
      ∀ ξ, (frames (W.T.holLine cxPt A)).HasMetric ξ →
        (1 - δ) * (manifoldIntegral (τ.form ^ (s+1) * ξ)).re ^ 2 <
          (manifoldIntegral (τ.form ^ (s+2))).re * (manifoldIntegral (τ.form ^ s * ξ ^ 2)).re →
        A.IsAmple := by
  let : PreconnectedSpace W.T.ratPt := (W.T.preconnected_complex_pt_iff cxPt).mpr inferInstance
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  obtain ⟨δ,hδ,hδ',he⟩ := strict_mixed_test hd τ p.val
  obtain ⟨a,ha,ht⟩ := eventual_trace_slope h W hd (by omega) τ p.val
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [ht] with m hm
  intro A hA ξ hξ htest
  exact ample_of_iso_strict W.T cxPt (.refl _) (hasMetric_projection τ hξ)
    (he ξ hξ.choose_spec.curvature ((mul_nonneg (Nat.cast_nonneg _) ha.le).trans_lt
      (hm _ hA ξ hξ)) htest)

/-- The family and first-degree growth are obtained from `BaseEstimate`.
The correction `E` may depend on the power. Its sole cost is its first
mixed degree, not a pointwise bound. Only the residual class is tested;
the marked line itself need not be ample. -/
theorem baseEstimate_mixed_criterion (hg : BaseEstimate h W) (hd : PureDim W.T.ratPt (s+2)) :
    ∃ N : ℕ → W.T.X.Line, (∀ m, BasePower h W m (N m)) ∧ ∀ τ : KForm W.T.ratPt,
      ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ ξ,
        (frames (W.T.holLine cxPt (N m))).HasMetric ξ →
        (m : ℝ) * c < (manifoldIntegral (τ.form ^ (s+1) * ξ)).re ∧
        ∀ E : W.T.X.Line, QEff E → ∀ ζ, (frames (W.T.holLine cxPt E)).HasMetric ζ →
          (manifoldIntegral (τ.form ^ (s+1) * ζ)).re ≤ (m : ℝ) * c →
          (1 - δ) * (manifoldIntegral (τ.form ^ (s+1) * (ξ - ζ))).re ^ 2 <
            (manifoldIntegral (τ.form ^ (s+2))).re *
              (manifoldIntegral (τ.form ^ s * (ξ - ζ) ^ 2)).re →
          (N m / E).IsAmple ∧ Big (N m) ∧ BaseBig h W := by
  obtain ⟨N,hN,hg'⟩ := baseEstimate_mixed_growth h W hg (s := s+1) hd
  let : PreconnectedSpace W.T.ratPt := (W.T.preconnected_complex_pt_iff cxPt).mpr inferInstance
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  refine ⟨N,hN,fun τ => ?_⟩
  obtain ⟨c,hc,ht⟩ := hg' τ
  obtain ⟨δ,hδ,hδ',he⟩ := strict_mixed_test hd τ p.val
  refine ⟨c,δ,hc,hδ,hδ',?_⟩
  filter_upwards [eventually_gt_atTop 0,ht] with m hm hmt
  intro ξ hξ
  refine ⟨hmt _ hξ,fun E hE ζ hζ hcost htest => ?_⟩
  have hdiv : (frames (W.T.holLine cxPt (N m / E))).HasMetric (ξ - ζ) := by
    rw [div_eq_mul_inv,map_mul,map_inv,sub_eq_add_neg]
    exact metric_mul hξ (Deng.SmoothMetric.inverse hζ)
  have hcur := hdiv.choose_spec.curvature
  have ht' : 0 < traceDegree τ p.val (ξ - ζ) := by
    have hpos : 0 < (manifoldIntegral (τ.form ^ (s+1) * (ξ - ζ))).re := by
      rw [mul_sub,map_sub,Complex.sub_re,sub_pos]
      exact hcost.trans_lt (hmt _ hξ)
    have eq := trace_mixed (s := s+1) hd τ p.val hcur
    have q := mul_pos (show (0 : ℝ) < ↑(s+1:ℕ) + 1 by positivity) hpos
    rw [← eq] at q
    exact pos_of_mul_pos_left q (Deng.SmoothMetric.volume_pos hd τ p.val).le
  have ha := ample_of_iso_strict W.T cxPt (.refl _) (hasMetric_projection τ hdiv)
    (he _ hcur ht' htest)
  have hb := ha.big.mul_qEff hE
  rw [div_mul_cancel] at hb
  exact ⟨ha,hb,m,N m,hm,hN m,hb⟩

/-- A version needing no knowledge of the implicit constants: it suffices
that the first mixed degree of the correction and the relative defect can
simultaneously be made small along arbitrarily high degrees of the actual
family. No rank or smoothness hypothesis on the marked metric. -/
theorem baseBig_of_mixed_approx (hg : BaseEstimate h W) (hd : PureDim W.T.ratPt (s+2))
    (τ : KForm W.T.ratPt)
    (ht : ∀ N : ℕ → W.T.X.Line, (∀ m, BasePower h W m (N m)) →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ ξ, (frames (W.T.holLine cxPt (N m))).HasMetric ξ ∧
        ∃ E : W.T.X.Line, QEff E ∧ ∃ ζ, (frames (W.T.holLine cxPt E)).HasMetric ζ ∧
          (manifoldIntegral (τ.form ^ (s+1) * ζ)).re ≤ (m : ℝ) * ε ∧
          (1 - ε) * (manifoldIntegral (τ.form ^ (s+1) * (ξ - ζ))).re ^ 2 <
            (manifoldIntegral (τ.form ^ (s+2))).re *
              (manifoldIntegral (τ.form ^ s * (ξ - ζ) ^ 2)).re) : BaseBig h W := by
  obtain ⟨N,hN,hg'⟩ := baseEstimate_mixed_criterion h W hg hd
  obtain ⟨c,δ,hc,hδ,_,he⟩ := hg' τ
  obtain ⟨m,⟨ξ,hξ,E,hE,ζ,hζ,hcost,htest⟩,hm⟩ :=
    ((ht N hN (min c δ) (lt_min hc hδ)).and_eventually he).exists
  have cost := hcost.trans (mul_le_mul_of_nonneg_left (min_le_left c δ) (Nat.cast_nonneg m))
  have test := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_right c δ) 1) (sq_nonneg _)) htest
  exact ((hm _ hξ).2 E hE _ hζ cost test).2.2

#print axioms Deng.SmoothMetric.poisson_trace
#print axioms Deng.SmoothMetric.window_trace
#print axioms Deng.SmoothMetric.trace_bound
#print axioms Deng.SmoothMetric.hasMetric_projection
#print axioms Deng.SmoothMetric.trace_top
#print axioms Deng.SmoothMetric.trace_mixed
#print axioms Deng.SmoothMetric.project_twice
#print axioms Deng.SmoothMetric.algebraicSpan_le
#print axioms Deng.SmoothMetric.projected_algebraic_scalar
#print axioms Deng.SmoothMetric.projected_scalar
#print axioms Deng.SmoothMetric.strict_of_primitive
#print axioms Deng.SmoothMetric.primitivePart_lower
#print axioms Deng.SmoothMetric.primitive_square
#print axioms Deng.SmoothMetric.mixed_square
#print axioms Deng.SmoothMetric.harmonic_radius
#print axioms Deng.SmoothMetric.harmonic_strict_radius
#print axioms Deng.SmoothMetric.mixed_defect
#print axioms Deng.SmoothMetric.strict_mixed_test
#print axioms graph_window
#print axioms trace_slope_boundary
#print axioms eventual_trace_slope
#print axioms eventual_ample_primitive
#print axioms baseBig_of_sublinear_primitive
#print axioms eventual_ample_scalar
#print axioms eventual_ample_rankOne
#print axioms eventual_ample_algebraicRankOne
#print axioms baseBig_of_algebraicRankOne
#print axioms baseBig_of_rankOne
#print axioms baseEstimate_mixed_growth
#print axioms eventual_ample_mixed
#print axioms baseEstimate_mixed_criterion
#print axioms baseBig_of_mixed_approx
end SelectedFrame.GriffithsPatch
end Positive.Active
end
