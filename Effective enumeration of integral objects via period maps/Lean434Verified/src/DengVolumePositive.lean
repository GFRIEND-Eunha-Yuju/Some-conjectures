import DengVolumeBridge

/-! # Top exterior power of the Griffiths curvature

We build the metric directly on the original smooth open base, without a completion or
an assumption on the boundary weights. We compute its diagonal in every chart before
passing to the full exterior power. The resulting top density detects exactly the
immersive locus, and integrates to a positive number on every chart compactum with
interior. A separate compactification estimate keeps the boundary and the fixed
semipositive twist explicit. Neither statement presupposes a volume comparison.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
open Deng.SmoothMetric
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option maxHeartbeats 5000000
open Scheme.IdealSheafData Analytic.Form Deng.SatSingular
open scoped ContDiff

namespace SelectedFrame.GriffithsPatch
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
open OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] discreteGL discreteGL_spec IsProjective.isProper
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
open ImmersedPolarized ImmersedMetric Q478.Twelve.PolarizedDifferential
open private diagonal_of_germ weight_smooth from DengBasePositive
open private disc_contact from DengVolumeBridge
open private smooth_log smooth_sq from DengSatSingular
open scoped ComplexOrder
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement

section OpenBase

open scoped Classical in
private def openFactor (I J : 𝓘) (x : P.O.ratPt) : ℂ :=
  if e : x ∈ I.domain h ∧ x ∈ J.domain h then I.factor J h e.1 e.2 rfl else 0

private theorem openFactor_eq (I J : 𝓘) {x : P.O.ratPt}
    (hi : x ∈ I.domain h) (hj : x ∈ J.domain h) :
    openFactor h I J x = I.factor J h hi hj rfl := dite_eq_left ⟨hi,hj⟩

/-- The actual determinant cocycle, directly on the affine window. -/
def periodCocycle : HolCocycle P.O.ratPt 𝓘 where
  domain I := I.domain h
  opened I := I.isOpen_domain h
  cover x := by
    obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
    exact ⟨I,hi⟩
  factor := openFactor h
  hol I J x hi hj := by
    apply I.hol_factor_along J h (a := id) (a' := id)
      ((I.isOpen_domain h).inter (J.isOpen_domain h)) ⟨hi,hj⟩
      continuous_id.continuousOn continuous_id.continuousOn regAt_id
      (fun _ e ↦ e.1) (fun _ e ↦ e.2) (fun _ _ ↦ rfl)
    exact fun _ e ↦ openFactor_eq h I J e.1 e.2
  ne I J _ hi hj := by rw [openFactor_eq h I J hi hj]; exact I.factor_ne J h hi hj rfl
  cocycle I J T _ hi hj ht := by
    rw [openFactor_eq h I J hi hj,openFactor_eq h J T hj ht,openFactor_eq h I T hi ht]
    exact I.factor_comp J T h hi hj ht rfl rfl

local notation "C" => periodCocycle h

/-- A raw weight. Its differences with frame logarithms, not the arbitrary anchor,
are smooth. -/
def periodWeight (x : P.O.ratPt) : ℝ := -Real.log (((C).anchor x).metric h x)

theorem periodWeight_frame {x : P.O.ratPt} {I : 𝓘} (hi : x ∈ I.domain h) :
    periodWeight h x - lns (vals ((C).frame I).val x) = -Real.log (I.metric h x) := by
  have hj := (C).mem_anchor x
  have he : I.metric h x = ‖vals ((C).frame I).val x‖ ^ 2 * ((C).anchor x).metric h x := by
    rw [(C).value_frame hi]
    change _ = ‖openFactor h I ((C).anchor x) x‖ ^ 2 * _
    rw [openFactor_eq h I _ hi hj]
    exact I.metric_glue _ h hi hj rfl
  rw [he,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (vals_ne _ _)))
    (((C).anchor x).metric_pos h hj).ne',periodWeight,lns]
  ring

private theorem period_good (x : P.O.ratPt) : Good (frames (C).line) (periodWeight h) x := by
  obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
  let a := vals ((C).frame I).val
  have ha : (frames (C).line).frame a x := ⟨_,(C).regular hi,rfl⟩
  intro g hg
  have hq := (frames (C).line).ratio ha hg
  have hn := div_ne_zero ((frames (C).line).ne_zero ha) ((frames (C).line).ne_zero hg)
  have e : (fun y ↦ -Real.log (I.metric h y) + lns ((a / g) y)) =ᶠ[𝓝 x]
      fun y ↦ periodWeight h y - lns (g y) := by
    filter_upwards [(I.isOpen_domain h).eventually_mem hi,(frames (C).line).persist hg,
      (frames (C).line).persist ha] with y hy hy' hy''
    have n := (frames (C).line).ne_zero hy'
    have u := lns_mul (div_ne_zero ((frames (C).line).ne_zero hy'') n) n
    rw [div_mul_cancel₀ _ n] at u
    have t := periodWeight_frame h hy
    change periodWeight h y - lns (a y) = _ at t
    rw [Pi.div_apply]; linarith only [u,t]
  constructor
  · have hs := smooth_log (smooth_sq hq.smoothAt) (pow_pos (norm_pos_iff.mpr hn) 2).ne'
    exact ((weight_smooth h hi).add hs).congr e
  · intro γ hγ he
    have hu : HolAt (a / g) (γ 0) := by rwa [he]
    have hn' : (a / g) (γ 0) ≠ 0 := by rw [he]; exact hn
    have ht : Tendsto γ (𝓝 0) (𝓝 x) := by rw [← he]; exact hγ.continuousAt.tendsto
    exact ((disc_contact h hi hγ he).add (Contact.lns_of_unit (hu.comp hγ).analyticAt hn')).congr
      (ht.eventually e)

/-- The Chern form of the original period metric, including critical points. -/
def periodForm : Form P.O.ratPt := (metric_of_good (period_good h)).choose

theorem periodForm_represents : (frames (C).line).Represents (periodWeight h) (periodForm h) :=
  (metric_of_good (period_good h)).choose_spec.1

theorem periodForm_semipositive : Semipositive (periodForm h) :=
  (metric_of_good (period_good h)).choose_spec.2

variable {n m : ℕ} {x : P.O.ratPt}

/-- Equality on every direction, with the `1 / π` normalization in `graphDiagonal`. -/
theorem periodForm_diagonal (c : Analytic.Chart P.O.ratPt (Cn n)) (hx : x ∈ c.source)
    (v : Cn n) : flat ((periodForm h).eval c.symm (c x)) v v = ↑(graphDiagonal h c x v) := by
  obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
  let U : TopologicalSpace.Opens P.O.ratPt := ⟨I.domain h,I.isOpen_domain h⟩
  have hU : c.symm (c x) ∈ U := by rw [c.left_inv hx]; exact hi
  have hz := c.map_source hx
  obtain ⟨u,hu,he⟩ := (periodForm_represents h).local_on
    (U := U) (f := vals ((C).frame I).val) (fun _ hy ↦ ⟨_,(C).regular hy,rfl⟩)
  let a := fun z ↦ -Real.log (I.metric h (c.symm z))
  have hv : u.value ∘ c.symm =ᶠ[𝓝 (c x)] fun y ↦ (a y : ℂ) := by
    filter_upwards [(c.symm_regAt hz).continuousAt.eventually (U.isOpen.eventually_mem hU)] with z h
    rw [Function.comp_apply,hu.eq _ h]
    exact congrArg Complex.ofReal (periodWeight_frame _ (I := I) h)
  exact diagonal_of_germ hz hU hu.deg he hv v (I.metric_levi_limit h c hz hU v)

/-- Regularity is detected by the *original* period differential, not just
by the nonvanishing of one coefficient of the Levi form. -/
theorem regular_iff_period_injective {I : 𝓘} (hi : x ∈ I.domain h) :
    ImmersedMetric.Regular (levi F P.wholeRefinement h x) ↔
      Function.Injective (differential I.D.period x) := by
  rw [I.levi_eq h hi,intrinsic_regular_iff,← LinearMap.ker_eq_bot,
    I.D.graded_kernel h (I.in_sheet h hi),LinearMap.ker_eq_bot]

open private graphPositive from DengBaseBigDim

theorem periodForm_strictAt (hr : ImmersedMetric.Regular (levi F P.wholeRefinement h x)) :
    StrictAt (periodForm h) x := by
  obtain ⟨n,c,hc⟩ := CManifold.exists_dim x
  refine ⟨n,c,hc,fun v hv ↦ ?_⟩
  rw [periodForm_diagonal h c hc v,Complex.ofReal_re]
  exact graphPositive h c hc hr hv

/-- Positive top wedge, evaluated on an arbitrary paired real basis. The degree is
read off from the chart, so there is no pure dimension or compactness hypothesis. -/
theorem periodForm_top_pos (c : Analytic.Chart P.O.ratPt (Cn n)) (hx : x ∈ c.source)
    (hr : ImmersedMetric.Regular (levi F P.wholeRefinement h x))
    (B : Basis (Fin m) ℝ (Cn n)) (hb : Paired B) :
    0 < Analytic.Ext.eval B (((periodForm h) ^ n).eval c.symm (c x)) := by
  have hz := c.map_source hx
  have hp := StrictAt.positive (periodForm_represents h).curvature c hz
    (by rw [c.left_inv hx]; exact periodForm_strictAt h hr)
  have ht := hp.eval_pow_pos B hb
  rw [cn_dim n] at ht
  rw [eval_pow _ _ (tests_chart c hz)]
  exact ht

theorem periodForm_top_of_injective {I : 𝓘} (hi : x ∈ I.domain h)
    (hr : Function.Injective (differential I.D.period x))
    (c : Analytic.Chart P.O.ratPt (Cn n)) (hx : x ∈ c.source)
    (B : Basis (Fin m) ℝ (Cn n)) (hb : Paired B) :
    0 < Analytic.Ext.eval B (((periodForm h) ^ n).eval c.symm (c x)) :=
  periodForm_top_pos h c hx ((regular_iff_period_injective h hi).mpr hr) B hb

/-- The same open dense set works for all charts, paired bases and period lifts. -/
theorem periodForm_top_open_dense :
    ∃ U : Set P.O.ratPt, IsOpen U ∧ Dense U ∧ ∀ x ∈ U,
      (∀ I : 𝓘, x ∈ I.domain h → Function.Injective (differential I.D.period x)) ∧
      ∀ {n m : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n)), x ∈ c.source →
        ∀ B : Basis (Fin m) ℝ (Cn n), Paired B →
          0 < Analytic.Ext.eval B (((periodForm h) ^ n).eval c.symm (c x)) := by
  obtain ⟨ho,hd⟩ := levi_regular_open_dense F P.wholeRefinement h
  exact ⟨_,ho,hd,fun _ hr ↦ ⟨fun _ hi ↦ (regular_iff_period_injective h hi).mp hr,
    fun c hc B hb ↦ periodForm_top_pos h c hc hr B hb⟩⟩

section Radical
open Analytic.Ext

/-- A nonzero null direction kills a top form: wedge one more covector,
then contract. This argument does not require a choice of orientation. -/
private theorem pow_zero_of_contract {η : Analytic.Ext (Cn n)} (hd : η.HasDeg 2)
    {v : Cn n} (hv : v ≠ 0) (hc : contract v η = 0) : η ^ n = 0 := by
  have hk (k : ℕ) : contract v (η ^ k) = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,contract_mul,ih,hc,zero_mul,mul_zero,add_zero]
  obtain ⟨a,ha⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hv
  let ℓ : Cov (Cn n) := a.restrictScalars ℝ
  have he : ι ℓ * η ^ n = 0 := by
    apply ((hasDeg_ι ℓ).mul (hd.pow n)).eq_zero_of_lt
    rw [real_dim,cn_dim]; omega
  have he' := contract_ι_mul v ℓ (η ^ n)
  rw [he,map_zero,hk,mul_zero,sub_zero] at he'
  exact (smul_eq_zero.mp he'.symm).resolve_left ha

/-- Symmetry here comes only from type `(1,1)`, not strict positivity. -/
private theorem flat_symm_of_type {η : Analytic.Ext (Cn n)} (ht : η.HasType 1 1)
    (v w : Cn n) : flat η v w = flat η w v := by
  have hJ (a b : Cn n) : flat η (Kahler.J a) b = Analytic.Ext.eval ![a,b] η := by
    have hw : Kahler.weil η = η := by
      rw [Kahler.weil_def, ← Analytic.Ext.weil_eq_pull J_apply, ht.weil_eq,
        sub_self, zpow_zero, one_smul]
    nth_rw 2 [← hw]
    rw [flat_apply,Kahler.weil_def,Analytic.Ext.eval_pull]
    congr 2
    funext i; fin_cases i <;> rfl
  calc
    _ = -flat η (Kahler.J (Kahler.J v)) w := by simp
    _ = _ := by
      rw [hJ,flat_apply]
      simp only [Analytic.Ext.eval_succ,Analytic.Ext.eval_zero,Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      rw [contract_comm,map_neg,neg_neg]

private theorem pow_zero_of_null_diag {η : Analytic.Ext (Cn n)} (ht : η.HasType 1 1)
    {v : Cn n} (hv : v ≠ 0) (he : ∀ w, flat η (v + w) (v + w) = flat η w w) :
    η ^ n = 0 := by
  have h0 : flat η v v = 0 := by simpa using he 0
  have hnull (w : Cn n) : flat η v w = 0 := by
    have eq := he w
    rw [map_add (flat η) v w] at eq
    change flat η v (v + w) + flat η w (v + w) = flat η w w at eq
    rw [map_add,map_add,h0,zero_add,
      flat_symm_of_type ht w v,← add_assoc,add_eq_right,← two_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left two_ne_zero
  apply pow_zero_of_contract ht.deg hv
  refine Analytic.Ext.HasDeg.ext_eval (n := 1) (ht.deg.contract v) (hasDeg_zero _) ?_
  intro w
  have eq := hnull (-Kahler.J (w 0))
  rw [flat_apply,map_neg,J_J,neg_neg,Analytic.Ext.eval_succ] at eq
  rw [map_zero,← eq]
  congr 2
  funext i; fin_cases i; rfl

end Radical

/-- At a critical point the entire top alternating tensor vanishes, not just
its value on one particular paired basis. -/
theorem periodForm_top_zero {I : 𝓘} (hi : x ∈ I.domain h)
    (hr : ¬ Function.Injective (differential I.D.period x))
    (c : Analytic.Chart P.O.ratPt (Cn n)) (hx : x ∈ c.source) :
    ((periodForm h) ^ n).eval c.symm (c x) = 0 := by
  have hker : LinearMap.ker (levi F P.wholeRefinement h (c.symm (c x))) ≠ ⊥ := by
    rwa [c.left_inv hx,I.levi_ker h hi,ne_eq,LinearMap.ker_eq_bot]
  obtain ⟨u,hu,hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let T := dHol c.symm (c x) ∘ (tgModel (c x)).symm
  have hT : Function.Surjective T := (c.symm.holIsoAt (c.map_source hx)).bijective_dHol.2.comp
    (tgModel (c x)).symm.surjective
  obtain ⟨v,rfl⟩ := hT u
  have hv : v ≠ 0 := by rintro rfl; simp [T] at hu'
  rw [eval_pow _ _ (tests_chart c (c.map_source hx))]
  apply pow_zero_of_null_diag ((periodForm_represents h).curvature.type.eval
    (c.symm_regAt (c.map_source hx))) hv
  intro w
  rw [periodForm_diagonal h c hx,periodForm_diagonal h c hx]
  have hz := LinearMap.mem_ker.mp hu
  have he := (levi_semipositive F P.wholeRefinement h _).1.eq (T v) (T w)
  rw [hz,LinearMap.zero_apply,map_zero] at he
  dsimp only [T,Function.comp_apply] at he hz
  simp only [graphDiagonal,map_add,hz,zero_add,he.symm]

/-- Exact top-degree rank test for the given period map, in any dimension. -/
theorem periodForm_top_pos_iff {I : 𝓘} (hi : x ∈ I.domain h)
    (c : Analytic.Chart P.O.ratPt (Cn n)) (hx : x ∈ c.source)
    (B : Basis (Fin m) ℝ (Cn n)) (hb : Paired B) :
    0 < Analytic.Ext.eval B (((periodForm h) ^ n).eval c.symm (c x)) ↔
      Function.Injective (differential I.D.period x) := by
  refine ⟨fun hp ↦ ?_,fun hr ↦ periodForm_top_of_injective h hi hr c hx B hb⟩
  by_contra he
  rw [periodForm_top_zero h hi he c hx,map_zero] at hp
  exact lt_irrefl _ hp

/-- Even at ramification points the density cannot contribute negative mass. -/
theorem periodForm_top_nonneg (c : Analytic.Chart P.O.ratPt (Cn n)) (hx : x ∈ c.source)
    (B : Basis (Fin m) ℝ (Cn n)) (hb : Paired B) :
    0 ≤ Analytic.Ext.eval B (((periodForm h) ^ n).eval c.symm (c x)) := by
  obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
  by_cases hr : Function.Injective (differential I.D.period x)
  · exact (periodForm_top_of_injective h hi hr c hx B hb).le
  · rw [periodForm_top_zero h hi hr c hx,map_zero]

open MeasureTheory in
/-- Genuine positive mass on *every* compact set with interior inside one
chart. We integrate the top power itself, without replacing it by a trace,
a bump or a reference volume. No global integrability at infinity is needed. -/
theorem periodForm_chartIntegral_pos (c : Analytic.Chart P.O.ratPt (Cn n))
    (B : Basis (Fin m) ℝ (Cn n)) (hb : Paired B)
    {K : Set P.O.ratPt} (hk : IsCompact K) (hs : K ⊆ c.source) (hi : (interior K).Nonempty) :
    0 < chartIntegral c B hk hs ((periodForm h) ^ n) := by
  let α := (periodForm h) ^ n
  have hn (z) (hz : z ∈ c '' K) : 0 ≤ Analytic.Ext.eval B (α.eval c.symm z) := by
    obtain ⟨y,hy,rfl⟩ := hz
    exact periodForm_top_nonneg h c (hs hy) B hb
  obtain ⟨ho,hd⟩ := levi_regular_open_dense F P.wholeRefinement h
  obtain ⟨y,hy⟩ := hi
  obtain ⟨x,hr,hx⟩ := hd.inter_nhds_nonempty (isOpen_interior.mem_nhds hy)
  have hz := c.map_source (hs (interior_subset hx))
  have hmem : ∀ᶠ z in 𝓝 (c x), z ∈ c '' K ∧ 0 < Analytic.Ext.eval B (α.eval c.symm z) := by
    have hx' := (isOpen_interior.inter ho).mem_nhds ⟨hx,hr⟩
    rw [← c.left_inv (hs (interior_subset hx))] at hx'
    filter_upwards [c.open_target.mem_nhds hz,(c.symm_regAt hz).continuousAt hx'] with z he ht
    refine ⟨⟨_,interior_subset ht.1,c.right_inv he⟩,?_⟩
    have p := periodForm_top_pos h c (c.map_target he) ht.2 B hb
    rwa [c.right_inv he] at p
  have meas := (compact_chart c hk hs).measurableSet
  rw [chartIntegral_eq]
  refine ⟨?_,(localIntegral_nonneg meas hn).2⟩
  change 0 < RCLike.re (localIntegral B (c '' K) (α.eval c.symm))
  have hg := integrable_chart c B hk hs α
  rw [localIntegral,← integral_re hg]
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hg.re).mpr
  · apply Measure.measure_pos_of_mem_nhds _ (x := c x)
    filter_upwards [hmem] with z ht using ⟨ht.2.1.ne',ht.1⟩
  · exact (ae_restrict_iff' meas).mpr (Eventually.of_forall fun z hz ↦ (hn z hz).1)

/-- In the compact case no extra volume comparison is needed for the
analytic integral. There is no assertion that the open base is compact. -/
theorem periodForm_mass_pos [CompactSpace P.O.ratPt] [Nonempty P.O.ratPt]
    (hd : PureDim P.O.ratPt n) : 0 < manifoldIntegral ((periodForm h) ^ n) := by
  obtain ⟨U,_,hU,hp⟩ := periodForm_top_open_dense h
  obtain ⟨x,hxU⟩ := hU.nonempty
  refine manifoldIntegral_pos _ ?_ x ?_
  · intro k e m B hb z hz
    have hn := pure_n hd e hz
    subst k
    have h0 := periodForm_top_nonneg h e (e.map_target hz) B hb
    rwa [e.right_inv hz] at h0
  · intro k e m B hb hx
    have hn := pure_n hd e (e.map_source hx)
    subst k
    exact (hp x hxU).2 e hx B hb

end OpenBase

section CompactModel
open private mass_continuous from DengBaseVolume

/-- Pass a *fixed* window comparison to the top mass of a semipositive
form by adding arbitrarily small Kähler errors. The constant is independent
of both the form and the scale. -/
private theorem semi_window_mass {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    [T2Space Y] [CompactSpace Y] {m : ℕ} (hd : PureDim Y (m+1)) (τ : KForm Y)
    {x : Y} {U : Set Y} (hU : U ∈ 𝓝 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : Form Y, Curvature α → Semipositive α → ∀ r : ℝ, 0 < r →
      (∀ y ∈ U, StrictAt (α - (r:ℂ) • τ.form) y) →
      c * r^(m+1) ≤ (manifoldIntegral (α^(m+1))).re := by
  obtain ⟨c,hc,bound⟩ := window_mass hd τ hU
  refine ⟨c,hc,fun α ha hs r hr hw ↦ ?_⟩
  have ht := (mass_continuous ha τ.form (m+1)).tendsto 0
  simp only [Complex.ofReal_zero,zero_smul,add_zero] at ht
  refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have ha' := ha.add ((curvature_kform τ).smul t)
  have hp : Strict (α + (t:ℂ) • τ.form) := by
    apply strict_of_cover ha'
    intro y
    obtain ⟨n,e,he⟩ := CManifold.exists_dim y
    refine ⟨n,e,he,fun v hv ↦ ?_⟩
    rw [eval_add,flat_apply,map_add,Complex.add_re,← flat_apply,← flat_apply]
    exact add_pos_of_nonneg_of_pos (hs _ _ (e.map_source he) v hv)
      (posCone_of (((strict_kform τ).smul ht) e _ (e.map_source he)) v hv)
  let σ : KForm Y := ⟨_,ha'.closed,fun e z hz ↦ hp e z hz⟩
  refine (bound σ r hr (fun y hy ↦ ?_)).le
  obtain ⟨n,e,he,hp'⟩ := hw y hy
  refine ⟨n,e,he,fun v hv ↦ ?_⟩
  dsimp only [σ]
  rw [add_sub_right_comm,eval_add,flat_apply,map_add,Complex.add_re,← flat_apply,← flat_apply]
  exact add_pos (hp' v hv) (posCone_of (((strict_kform τ).smul ht) e _ (e.map_source he)) v hv)

variable (W : WindowCompletion P.O)
local notation "imagePt" => (W.j.pt : P.O.ratPt → W.T.ratPt)

/-- Quantitative compactification statement for ordinary marked degrees. The
constant is fixed *before* the collar twist. For each such twist a single
semipositive `B` works for all degrees, lines and collar weights. The line
whose mass is estimated includes both `B` and the reduced boundary. -/
theorem periodForm_twisted_mass_lower {m : ℕ} (hp : PureDim W.T.ratPt (m+1)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ T : W.T.X.Line, ∃ B : W.T.X.Line,
      (∃ β, (frames (W.T.holLine cxPt B)).HasMetric β ∧ Semipositive β) ∧
      ∀ (d : ℕ) (A : W.T.X.Line), 0 < d → BasePower h W d A →
      ∀ (V : Set W.T.ratPt) (ψ : W.T.ratPt → ℝ), IsOpen V →
      (∀ y : W.T.ratPt, y.val.support ∈ W.edge → y ∈ V) →
      (∀ y ∈ V, Good (frames (W.T.holLine cxPt (T * A))) ψ y) →
      let D := W.T.holLine cxPt (A * boundaryLine W.edge * B)
      (∃ α, (frames D).HasMetric α ∧ Semipositive α) ∧
      ∀ α, (frames D).HasMetric α → C₀ * (d:ℝ)^(m+1) ≤ (manifoldIntegral (α^(m+1))).re := by
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := W.T.π)
  obtain ⟨κ,_⟩ := FS.reference (ι := ι)
  let τ := kform W.T cxPt i κ
  obtain ⟨p,U,a,hU,ha,win⟩ := graph_window h W τ hp
  obtain ⟨_,⟨y,_,rfl⟩,hy⟩ := (regular_base_dense h W).inter_nhds_nonempty
    (show interior U ∈ 𝓝 p from interior_mem_nhds.mpr hU)
  have : LocallyCompactSpace P.O.ratPt := (W.j.isOpenEmbedding_pt cxPt).locallyCompactSpace
  obtain ⟨K,hK,hyK,hKU⟩ := exists_compact_subset
    (isOpen_interior.preimage (W.j.continuous_pt cxPt)) hy
  have hV : imagePt '' K ∈ 𝓝 (imagePt y) :=
    (W.j.isOpenEmbedding_pt cxPt).image_mem_nhds.mpr (mem_interior_iff_mem_nhds.mp hyK)
  obtain ⟨c,hc,bound⟩ := semi_window_mass hp τ hV
  refine ⟨c * (a/2)^(m+1),by positivity,fun T ↦ ?_⟩
  obtain ⟨B,β,hb,hb',build⟩ := graph_metric_of_collar h W T
  refine ⟨B,⟨β,hb,hb'⟩,fun d A hd hm V ψ hv hcov hg ↦ ?_⟩
  obtain ⟨η,hη,hs,he⟩ := build d A hm V ψ hv hcov hg K hK
  have hD := metric_mul hη hb
  rw [← map_mul,← map_mul] at hD
  refine ⟨⟨_,hD,hs⟩,fun α hα ↦ ?_⟩
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [metric_mass_eq hα hD, mul_assoc, ← mul_pow]
  refine bound _ hD.choose_spec.curvature hs _ (by positivity) ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨j,e,hj,ej,hx',hw⟩ := win x (interior_subset (hKU hx))
  let g := j.symm.trans e
  have hz : e x ∈ g.target :=
    ⟨e.map_source hx',show e.symm (e x) ∈ j.source by rwa [e.left_inv hx']⟩
  have eq : g.symm (e x) = imagePt x := by
    change j (e.symm (e x)) = _; rw [e.left_inv hx',ej]
  refine ⟨m+1,g,by rw [← eq]; exact g.map_target hz,fun v hv ↦ ?_⟩
  rw [← eq,g.right_inv hz,eval_sub,eval_add,eval_smul,flat_apply,map_sub,map_add,map_smul,
    Complex.sub_re,Complex.add_re,smul_eq_mul,Complex.re_ofReal_mul,
    ← flat_apply,← flat_apply,← flat_apply]
  have t := posCone_of (τ.positive g hz) v hv
  have le := mul_le_mul_of_nonneg_left (hw v) hd'.le
  change (d:ℝ) * (a * (flat (τ.form.eval g.symm (e x)) v v).re) ≤ _ at le
  have ht := he x hx j hj ej e hx' v
  change (flat (η.eval g.symm (e x)) v v).re = _ at ht
  rw [ht]
  linarith only [le,hb' g (e x) hz v hv,mul_pos hd' (mul_pos ha t)]

end CompactModel

end SelectedFrame.GriffithsPatch

#print axioms SelectedFrame.GriffithsPatch.periodCocycle
#print axioms SelectedFrame.GriffithsPatch.periodWeight
#print axioms SelectedFrame.GriffithsPatch.periodWeight_frame
#print axioms SelectedFrame.GriffithsPatch.periodForm
#print axioms SelectedFrame.GriffithsPatch.periodForm_represents
#print axioms SelectedFrame.GriffithsPatch.periodForm_semipositive
#print axioms SelectedFrame.GriffithsPatch.periodForm_diagonal
#print axioms SelectedFrame.GriffithsPatch.regular_iff_period_injective
#print axioms SelectedFrame.GriffithsPatch.periodForm_strictAt
#print axioms SelectedFrame.GriffithsPatch.periodForm_top_pos
#print axioms SelectedFrame.GriffithsPatch.periodForm_top_of_injective
#print axioms SelectedFrame.GriffithsPatch.periodForm_top_open_dense
#print axioms SelectedFrame.GriffithsPatch.periodForm_top_zero
#print axioms SelectedFrame.GriffithsPatch.periodForm_top_pos_iff
#print axioms SelectedFrame.GriffithsPatch.periodForm_top_nonneg
#print axioms SelectedFrame.GriffithsPatch.periodForm_chartIntegral_pos
#print axioms SelectedFrame.GriffithsPatch.periodForm_mass_pos
#print axioms SelectedFrame.GriffithsPatch.periodForm_twisted_mass_lower

end Positive.Active
end
