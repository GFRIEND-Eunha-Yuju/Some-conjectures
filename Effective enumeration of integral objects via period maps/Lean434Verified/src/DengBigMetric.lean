import DengAnalyticLine
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormPoincare

/-! # Bigness from curvature and from corrections on the null directions

We work with the metric of the actual holomorphic line (up to holomorphic
isomorphism). First we prove very ampleness of high powers with any fixed
twist. The negative hyperplane twist in the generation estimate is essential.

For semipositive curvature strict at one point we prove an analytic top
integral estimate, even after any fixed inverse twist. We do not identify
it with the algebraic volume. On curves we correct the metric by Hodge
projection, obtaining ampleness. In arbitrary dimension we also give two
corrections: an inverse rationally effective twist tested only on null
vectors, and a global potential constructed from frames over connected
components of the degeneracy locus (automatic for totally disconnected
loci).
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Filter TopologicalSpace
open scoped Topology
namespace Positive.Active.Deng.SmoothMetric
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof

section Metric
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
  {η ζ : Form Y} {L M : HolLine Y}

/-- Extend a metric specified on a covering family of frames to all frames. -/
private theorem metric_of_subframes {F G : Frames Y}
    (h : F.HasMetric η) (inc : ∀ {f x}, F.frame f x → G.frame f x) : G.HasMetric η := by
  obtain ⟨φ,h⟩ := h
  refine ⟨φ, fun x g hg => ?_⟩
  obtain ⟨f,hf⟩ := F.cover x
  let U := F.dom f ⊓ G.dom g
  obtain ⟨u,hu,du⟩ := h.local_on (U := U) (fun _ hy => hy.1)
  obtain ⟨v,hv,dv⟩ := hu.change_frame (g := g) (fun _ hy => F.ne_zero hy.1)
    (fun _ hy => G.ne_zero hy.2) (fun _ hy => G.ratio (inc hy.1) hy.2)
  exact ⟨U,v,⟨hf,hg⟩,hv.deg,hv.eq,dv.trans du⟩

theorem metric_mul (h : (frames L).HasMetric η) (g : (frames M).HasMetric ζ) :
    (frames (L * M)).HasMetric (η + ζ) := by
  apply metric_of_subframes (h.tensor g)
  rintro _ x ⟨_,_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨u * v, hu.mul hv, map_mul vals _ _⟩

theorem metric_pow (h : (frames L).HasMetric η) (n : ℕ) :
    (frames (L ^ n)).HasMetric ((n : ℂ) • η) := by
  have g := h.zpow n
  rw [Int.cast_natCast] at g
  rw [← zpow_natCast]
  apply metric_of_subframes g
  rintro _ x ⟨_,⟨u,hu,rfl⟩,rfl⟩
  exact ⟨u ^ (n : ℤ), hu.zpow _, vals_zpow _ _⟩

variable [T2Space Y] [CompactSpace Y]

/-- The twisting line `M` is arbitrary. Dominate its metric and the Kodaira
threshold simultaneously, using the given strictly positive curvature. -/
theorem generated_div_of_strict (h : (frames L).HasMetric η) (p : Strict η)
    {H : HolLine Y} {ω : KForm Y} (hi : (frames H).Isolates)
    (hr : (frames H).HasMetric ω.form) (M : HolLine Y) :
    ∀ᶠ n : ℕ in atTop, Generated ((L ^ n * M) / H) := by
  let α : KForm Y := ⟨η,h.choose_spec.curvature.closed,fun e _ hy => p e _ hy⟩
  obtain ⟨C,hC⟩ := exists_bound ω
  obtain ⟨ζ,c,g⟩ := (frames M).metric
  obtain ⟨r,hr'⟩ := strict_large α (c.sub ((curvature_kform ω).smul C))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r)] with n hn
  have q := hr'.add (p.smul (sub_pos.mpr hn))
  have met := metric_mul (metric_pow h n) g
  have above : Above ((n : ℂ) • η + ζ) ω C := by
    change Strict _
    change Strict (ζ - (C : ℂ) • ω.form + (r : ℂ) • η + (↑((n : ℝ) - r) : ℂ) • η) at q
    convert q using 1
    push_cast; module
  have gen := generated_twist (hC _ _ hi hr _ met.choose_spec.curvature met above)
  rwa [zpow_neg, zpow_one, ← div_eq_mul_inv] at gen
end Metric

section Algebraic
variable {k : Type} [Field k] (X : SchFT k) [Smooth X.π] [IsProjective X.π]
    (s : (Sp k).pt ℂ) {L : X.X.Line} {A : HolLine (X.pt s)} {η : Form (X.pt s)}

/-- The same fixed algebraic hyperplane pays for very ampleness for all
sufficiently large exponents. No comparison or GAGA hypothesis is supplied. -/
theorem veryAmple_of_iso_strict (e : (X.holLine s L).Isomorphic A)
    (h : (frames A).HasMetric η) (p : Strict η) (M : X.X.Line) :
    ∀ᶠ n : ℕ in atTop, (L ^ n * M).IsVeryAmple X.π := by
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  let H := i.lineMap (PSpace.O1 _)
  have hv : H.IsVeryAmple X.π := ⟨ι,inferInstance,i,inferInstance,.refl _⟩
  obtain ⟨τ,hτ⟩ := FS.reference (ι := ι)
  obtain ⟨hi,hr⟩ := FS_properties X s i hτ
  filter_upwards [generated_div_of_strict h p hi hr (X.holLine s M)] with n hn
  have gen : ((L ^ n * M) / H).GloballyGenerated := by
    apply gen_descent X s
    rw [map_div, map_mul, map_pow, div_eq_mul_inv]
    exact AnalyticLine.generated_iso (((e.symm.pow n).mul (.refl _)).mul (.refl _)) hn
  simpa only [mul_div_cancel] using hv.mul_globallyGenerated gen

theorem ample_of_iso_strict (e : (X.holLine s L).Isomorphic A)
    (h : (frames A).HasMetric η) (p : Strict η) : L.IsAmple := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  obtain ⟨n,hn,hv⟩ := ((eventually_gt_atTop 0).and (veryAmple_of_iso_strict X s e h p 1)).exists
  rw [mul_one] at hv
  exact (LineBundle.isAmple_pow_iff hn).mp hv.isAmple

theorem big_of_strict [IsIntegral X.X] (h : (frames (X.holLine s L)).HasMetric η)
    (p : Strict η) : Big L := (ample_of_iso_strict X s (.refl _) h p).big
end Algebraic

section NullLocus
variable {Y : Type} [TopologicalSpace Y] [Plots Y] {η ζ : Form Y}

/-- A single chart suffices at each point. -/
def StrictAt (η : Form Y) (x : Y) : Prop :=
  ∃ (d : ℕ) (e : Chart Y (Cn d)), x ∈ e.source ∧ PosCone (η.eval e.symm (e x))

/-- Only the null directions of `η` are tested, with no prescribed uniform
constant. In particular this is vacuous at every strictly positive point. -/
def PositiveOnNullAt (η ζ : Form Y) (x : Y) : Prop :=
  ∃ (d : ℕ) (e : Chart Y (Cn d)), x ∈ e.source ∧ ∀ v, v ≠ 0 →
    (flat (η.eval e.symm (e x)) v v).re = 0 → 0 < (flat (ζ.eval e.symm (e x)) v v).re

theorem StrictAt.onNull {x : Y} (h : StrictAt η x) (ζ : Form Y) : PositiveOnNullAt η ζ x := by
  obtain ⟨d,e,hx,h⟩ := h
  exact ⟨d,e,hx,fun v hv h0 => ((h v hv).ne' h0).elim⟩

theorem StrictAt.onNull_right {x : Y} (h : StrictAt ζ x) (η : Form Y) :
    PositiveOnNullAt η ζ x := by
  obtain ⟨d,e,hx,h⟩ := h
  exact ⟨d,e,hx,fun v hv _ => h v hv⟩

theorem isOpen_strictAt (η : Form Y) : IsOpen {x | StrictAt η x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨d,e,hx,hp⟩
  have c := (η.smoothAt_eval (tests_chart e (e.map_source hx))).continuousAt.comp
    (f := e) (e.continuousAt hx)
  filter_upwards [e.open_source.eventually_mem hx,c.eventually (cone_nhds hp)] with y hy hp'
  exact ⟨d,e,hy,hp'⟩

private theorem compact_threshold {T : Type} [TopologicalSpace T] {K : Set T}
    (hc : IsCompact K) (P : ℕ → T → Prop)
    (mono : ∀ {n m : ℕ}, n ≤ m → ∀ y, P n y → P m y)
    (loc : ∀ y ∈ K, ∃ n, ∀ᶠ z in 𝓝 y, P n z) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, P n y := by
  let U (n : ℕ) := interior {y | P n y}
  have cover : K ⊆ ⋃ n, U n := by
    intro y hy
    obtain ⟨n,hn⟩ := loc y hy
    exact Set.mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr hn⟩
  have inc : Monotone U := fun _ _ h => interior_mono fun y hy => mono h y hy
  obtain ⟨n,hn⟩ := hc.elim_directed_cover U (fun _ => isOpen_interior) cover inc.directed_le
  filter_upwards [eventually_ge_atTop n] with m hm y hy
  exact mono hm y (interior_subset (hn hy))

private lemma eval_sum {d : ℕ} (a b : Analytic.Ext (Cn d)) (v : Cn d) (n : ℕ) :
    (flat ((n : ℂ) • a + b) v v).re = (n : ℝ) * (flat a v v).re + (flat b v v).re := by
  rw [flat_apply, map_add, map_smul, smul_eq_mul, Complex.add_re,
    ← Complex.ofReal_natCast, Complex.re_ofReal_mul, ← flat_apply, ← flat_apply]

private theorem cone_threshold {d : ℕ} {a b : Analytic.Ext (Cn d)}
    (ha : ∀ v, v ≠ 0 → 0 ≤ (flat a v v).re)
    (hb : ∀ v, v ≠ 0 → (flat a v v).re = 0 → 0 < (flat b v v).re) :
    ∃ n : ℕ, PosCone ((n : ℂ) • a + b) := by
  let P (n : ℕ) (v : Cn d) := 0 < (n : ℝ) * (flat a v v).re + (flat b v v).re
  have mono : ∀ {n m : ℕ}, n ≤ m → ∀ y, P n y → P m y := by
    intro n m h v hv
    have hp : 0 ≤ (flat a v v).re := by
      by_cases h0 : v = 0
      · simp [h0]
      exact ha v h0
    exact lt_of_lt_of_le hv (add_le_add_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr h) hp) _)
  have loc : ∀ v ∈ Metric.sphere (0 : Cn d) 1, ∃ n, ∀ᶠ y in 𝓝 v, P n y := by
    intro v hv
    have ne : v ≠ 0 := by rintro rfl; simp at hv
    have ex : ∃ n, P n v := by
      rcases (ha v ne).eq_or_lt with h0 | hpos
      · exact ⟨0,by simpa only [P,Nat.cast_zero,zero_mul,zero_add] using hb v ne h0.symm⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (-(flat b v v).re / (flat a v v).re)
      exact ⟨n, by unfold P; linarith [(div_lt_iff₀ hpos).mp hn]⟩
    obtain ⟨n,hn⟩ := ex
    have cont (c : Analytic.Ext (Cn d)) : Continuous (fun z => (flat c z z).re) :=
      Complex.continuous_re.comp ((flat c).continuous_of_finiteDimensional.clm_apply continuous_id)
    exact ⟨n, ((continuous_const.mul (cont a)).add (cont b)).continuousAt.eventually
      (lt_mem_nhds hn)⟩
  obtain ⟨n,hn⟩ := (compact_threshold (isCompact_sphere ..) P mono loc).exists
  refine ⟨n, fun v hv => ?_⟩
  have pos := norm_pos_iff.mpr hv
  have m : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg pos.le,
      inv_mul_cancel₀ pos.ne']
  have p := hn _ m
  unfold P at p
  rw [← eval_sum, map_smul (flat _), smul_apply, map_smul, Complex.real_smul,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at p
  exact pos_of_mul_pos_right (pos_of_mul_pos_right p (by positivity)) (by positivity)

variable [CManifold Y] [CompactSpace Y]

/-- Compactness is used twice: on the unit sphere, then on the base. There is
no quantitative lower bound in the hypotheses, even in the null directions. -/
theorem strict_of_positiveOnNull (c : Curvature η) (g : Curvature ζ)
    (p : Semipositive η) (q : ∀ x, PositiveOnNullAt η ζ x) :
    ∀ᶠ n : ℕ in atTop, Strict ((n : ℂ) • η + ζ) := by
  let P (n : ℕ) := StrictAt ((n : ℂ) • η + ζ)
  have mono : ∀ {n m : ℕ}, n ≤ m → ∀ y, P n y → P m y := by
    rintro n m h y ⟨d,e,hy,hp⟩
    refine ⟨d,e,hy,fun v hv => ?_⟩
    have hn := hp v hv
    rw [Form.eval_add, Form.eval_smul, eval_sum] at hn ⊢
    exact lt_of_lt_of_le hn (add_le_add_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr h) (p e _ (e.map_source hy) v hv)) _)
  have loc : ∀ x ∈ (Set.univ : Set Y), ∃ n, ∀ᶠ y in 𝓝 x, P n y := by
    intro x _
    obtain ⟨d,e,hx,hq⟩ := q x
    obtain ⟨n,hn⟩ := cone_threshold (p e _ (e.map_source hx)) hq
    refine ⟨n,(isOpen_strictAt _).eventually_mem (x := x) ?_⟩
    exact ⟨d,e,hx,by rwa [Form.eval_add, Form.eval_smul]⟩
  filter_upwards [compact_threshold isCompact_univ P mono loc] with n hn
  apply strict_of_cover _ (fun x => hn x trivial)
  simpa only [Complex.ofReal_natCast] using (c.smul n).add g
end NullLocus

section Correction
variable {k : Type} [Field k] (X : SchFT k) [Smooth X.π] [IsProjective X.π]
    (s : (Sp k).pt ℂ) {L E : X.X.Line} {A : HolLine (X.pt s)} {η ζ : Form (X.pt s)}

/-- A fixed inverse twist suffices, and its curvature only has to be checked
on the null vectors. The same twist works for **all** large powers. -/
theorem ample_div_of_positiveOnNull (e : (X.holLine s L).Isomorphic A)
    (h : (frames A).HasMetric η) (p : Semipositive η)
    (g : (frames (X.holLine s E)).HasMetric ζ) (q : ∀ x, PositiveOnNullAt η (-ζ) x) :
    ∀ᶠ n : ℕ in atTop, (L ^ n / E).IsAmple := by
  have gi := inverse g
  filter_upwards [strict_of_positiveOnNull h.choose_spec.curvature gi.choose_spec.curvature p q]
    with n hn
  apply ample_of_iso_strict X s _ (metric_mul (metric_pow h n) gi) hn
  rw [div_eq_mul_inv,map_mul,map_pow,map_inv]
  exact (e.pow n).mul (.refl _)

/-- The correcting line need only be rationally effective. Its curvature may
have either sign at points where the original curvature is positive definite. -/
theorem big_of_positiveOnNull [IsIntegral X.X] (e : (X.holLine s L).Isomorphic A)
    (h : (frames A).HasMetric η) (p : Semipositive η) (he : QEff E)
    (g : (frames (X.holLine s E)).HasMetric ζ) (q : ∀ x, PositiveOnNullAt η (-ζ) x) :
    Big L := by
  obtain ⟨n,hn,hA⟩ := ((eventually_gt_atTop 0).and
    (ample_div_of_positiveOnNull X s e h p g q)).exists
  have hb := hA.big.mul_qEff he
  rw [div_mul_cancel] at hb
  exact hb.of_pow hn
end Correction

section Integral
open Analytic.Form
open scoped ComplexOrder
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] {η : Form Y}

/-- Transport strict positivity at just one point to any chart through it. -/
theorem StrictAt.positive (c : Curvature η) {n : ℕ} (g : Chart Y (Cn n))
    {y : Cn n} (hy : y ∈ g.target) (hp : StrictAt η (g.symm y)) :
    Positive (η.eval g.symm y) := by
  obtain ⟨_,e,h,p⟩ := hp
  have r : Analytic.Ext.bar (η.eval e.symm (e (g.symm y))) = _ := (eval_bar ..).symm
  rw [c.real] at r
  have t := c.type.eval (e.symm_regAt (e.map_source h))
  refine positive_of_chart (g.symm.holIsoAt hy).holImmersionAt e h ⟨t.deg,r,?_,?_⟩
  · rw [weil_def, ← Analytic.Ext.weil_eq_pull J_apply, t.weil_eq, sub_self, zpow_zero, one_smul]
  · intro v ne
    rw [← flat_apply]
    refine ⟨p v ne, ?_⟩
    rw [flat_apply]
    exact (Complex.conj_eq_iff_im.mp (by rw [← Analytic.Ext.eval_bar, r])).symm

private theorem strict_perturb (c : Curvature η) (p : Semipositive η) (τ : KForm Y)
    {t : ℝ} (ht : 0 < t) : Strict (η + (t : ℂ) • τ.form) := by
  apply strict_of_cover (c.add ((curvature_kform τ).smul t))
  intro x
  obtain ⟨n,e,hx⟩ := CManifold.exists_dim x
  refine ⟨n,e,hx,fun v hv => ?_⟩
  rw [eval_add, flat_apply, map_add, Complex.add_re, ← flat_apply, ← flat_apply]
  exact add_pos_of_nonneg_of_pos (p e _ (e.map_source hx) v hv)
    (posCone_of (((strict_kform τ).smul ht) e _ (e.map_source hx)) v hv)

variable [T2Space Y] [CompactSpace Y]

/-- The actual top curvature integral is positive in every dimension. This
is an analytic integral, not the asymptotic algebraic section count. -/
theorem integral_pow_pos_of_strictAt {d : ℕ} (hd : PureDim Y d) (τ : KForm Y)
    (c : Curvature η) (p : Semipositive η) {x : Y} (hx : StrictAt η x) :
    0 < manifoldIntegral (η ^ d) := by
  refine manifoldIntegral_pos _ ?_ x ?_
  · intro n e m b hb y hy
    let F (t : ℝ) := Analytic.Ext.eval b
      ((η.eval e.symm y + (t : ℂ) • τ.form.eval e.symm y) ^ d)
    have hF : Continuous F := (Analytic.Ext.eval b).continuous_of_finiteDimensional.comp
      ((continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).pow d)
    have h0 : 0 ≤ F 0 := by
      refine ge_of_tendsto (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hp := (strict_perturb c p τ (show 0 < t from ht) e y hy).eval_pow_pos b hb
      rw [eval_add, eval_smul, (cn_dim n).trans (pure_n hd e hy).symm] at hp
      exact hp.le
    rw [eval_pow η d (tests_chart e hy)]
    simpa only [F,Complex.ofReal_zero,zero_smul,add_zero] using h0
  · intro n e m b hb hy
    have hp := StrictAt.positive c e (e.map_source hy) (by rwa [e.left_inv hy])
    rw [eval_pow η d (tests_chart e (e.map_source hy)),
      (pure_n hd e (e.map_source hy)).trans (cn_dim n).symm]
    exact hp.eval_pow_pos b hb

variable [PreconnectedSpace Y]

omit [T2Space Y] [CompactSpace Y] in
private theorem constant_of_closed (x : Y) {α : Form Y} (ha : α.HasDeg 0) (hc : d α = 0) :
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

/-- In dimension one the Lefschetz lowering operator takes a harmonic top
form to a closed zero-form, hence to a constant. -/
private theorem projection_curve (hd : PureDim Y 1) (τ : KForm Y) (x : Y)
    (c : Curvature η) : ∃ a : ℂ, τ.P η = a • τ.form := by
  have h2 : (τ.P η).HasDeg 2 := τ.P_deg c.type.deg
  have h0 : (τ.Λ (τ.P η)).HasDeg 0 := τ.Λ_deg h2
  have hc : d (τ.Λ (τ.P η)) = 0 := by
    apply τ.d_harmonic
    rw [τ.mem_harmonic, τ.lap_Λ hd, τ.mem_harmonic.mp (τ.P_mem _), map_zero]
  have htop : τ.L (τ.P η) = 0 := by
    rw [τ.L_apply]
    exact (τ.type.deg.mul h2).eq_zero_of_dim fun y _ => ⟨1,hd y,by decide⟩
  have hH := (τ.H_eq hd).mpr h2
  change τ.L (τ.Λ (τ.P η)) - τ.Λ (τ.L (τ.P η)) = _ at hH
  rw [htop,map_zero,sub_zero,constant_of_closed x h0 hc,map_smul,τ.L_apply,mul_one] at hH
  norm_num at hH
  exact ⟨_,hH.symm⟩

/-- A positive curvature integral suffices on a curve. We construct a new
metric on the *same* line by an exact real potential, with neither a prescribed
positive representative nor a separate descent assumption. -/
theorem strict_metric_of_integral_curve (hd : PureDim Y 1) (τ : KForm Y) (x : Y)
    {A : HolLine Y} (h : (frames A).HasMetric η) (hi : 0 < manifoldIntegral η) :
    ∃ ζ, (frames A).HasMetric ζ ∧ Strict ζ := by
  have c := h.choose_spec.curvature
  obtain ⟨a,ha⟩ := projection_curve hd τ x c
  have eq := τ.d_K_closed c.closed
  rw [ha] at eq
  have hτ : 0 < manifoldIntegral τ.form := by
    have s := strict_kform τ
    obtain ⟨n,e,hx⟩ := CManifold.exists_dim x
    have p : Semipositive τ.form := fun _ g z hz v hv => (posCone_of (s g z hz) v hv).le
    simpa only [pow_one] using integral_pow_pos_of_strictAt hd τ (curvature_kform τ) p
      (x := x) ⟨n,e,hx,posCone_of (s e _ (e.map_source hx))⟩
  have hpos : 0 < a := by
    have e := manifoldIntegral_stokes (τ.K η)
    rw [eq,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at e
    rw [← (div_eq_iff hτ.ne').mpr e]
    exact div_pos hi hτ
  have ar : (a.re : ℂ) = a := Complex.ext rfl (Complex.pos_iff.mp hpos).2
  have ac := (curvature_kform τ).smul a.re
  rw [ar] at ac
  obtain ⟨u,du,ru,eu⟩ := ddbar_exact τ (ac.sub c)
    ⟨-τ.K η,by rw [map_neg,eq,neg_sub]⟩
  have hm := h.shift du ru
  rw [eu,add_sub_cancel] at hm
  refine ⟨_,hm,?_⟩
  intro n e z hz
  rw [eval_smul]
  exact (τ.positive e hz).smul a hpos
end Integral

section Projective
open scoped ComplexOrder
variable {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k)
  [Smooth X.π] [IsProjective X.π] [IsIntegral X.X] (s : (Sp k).pt ℂ)
  {L : X.X.Line} {A : HolLine (X.pt s)} {η : Form (X.pt s)}

/-- On an integral smooth projective curve, a semipositive metric which is
strictly positive at one point already gives ampleness. -/
theorem ample_of_strictAt_curve (e : (X.holLine s L).Isomorphic A)
    (h : (frames A).HasMetric η) (p : Semipositive η) {x : X.pt s}
    (hx : StrictAt η x) (hd : cdim x = 1) : L.IsAmple := by
  let : PreconnectedSpace (X.pt s) := (X.preconnected_complex_pt_iff s).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := X.pt s))).mpr cdim_eventually
  have dim : PureDim (X.pt s) 1 := fun y => hasDim_iff.mpr
    ((loc.apply_eq_of_preconnectedSpace y x).trans hd)
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨ω,_⟩ := FS.reference (ι := ι)
  let τ := kform X s i ω
  have hp := integral_pow_pos_of_strictAt dim τ h.choose_spec.curvature p hx
  rw [pow_one] at hp
  obtain ⟨_,hm,hs⟩ := strict_metric_of_integral_curve dim τ x h hp
  exact ample_of_iso_strict X s e hm hs

theorem big_of_strictAt_curve (h : (frames (X.holLine s L)).HasMetric η)
    (p : Semipositive η) {x : X.pt s} (hx : StrictAt η x) (hd : cdim x = 1) : Big L :=
  (ample_of_strictAt_curve X s (.refl _) h p hx hd).big
end Projective

section LocalCorrection
open Analytic.Form
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

private theorem clopen_of_component [CompactSpace Y] (y : Y) {U : Set Y}
    (ho : IsOpen U) (hs : connectedComponent y ⊆ U) :
    ∃ V : Set Y, y ∈ V ∧ IsClopen V ∧ V ⊆ U := by
  let N := {S : Set Y // IsClopen S ∧ y ∈ S}
  have : Nonempty N := ⟨⟨_,isClopen_univ,trivial⟩⟩
  have dir : Directed (· ⊇ ·) (fun S : N => S.val) := by
    rintro ⟨S,hS,hy⟩ ⟨T,hT,hy'⟩
    exact ⟨⟨S ∩ T,hS.inter hT,hy,hy'⟩,Set.inter_subset_left,Set.inter_subset_right⟩
  rw [connectedComponent_eq_iInter_isClopen] at hs
  obtain ⟨S,hS⟩ := exists_subset_nhds_of_compactSpace dir (fun S => S.property.1.isClosed)
    (ho.mem_nhdsSet.mpr hs)
  exact ⟨S.val,S.property.2,S.property.1,hS⟩

variable [Plots Y] [CManifold Y]

omit [T2Space Y] in
private theorem ddbar_eqAt_of_value {U : Opens Y} {u : Form Y U} {w : Form Y}
    (du : u.HasDeg 0) (dw : w.HasDeg 0) {x : Y} (hx : x ∈ U)
    (he : w.value =ᶠ[𝓝 x] u.value) : (ddbar w).EqAt (ddbar u) x := by
  obtain ⟨V,hs,ho,hx'⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds hx) he)
  let W : Opens Y := ⟨V,ho⟩
  have hW : W ≤ U := fun _ h => (hs h).1
  have e := (restr_eq_restr (α := w) (β := u) (le_top : W ≤ ⊤) hW).mpr
    fun _ h => (dw.eqAt_iff du).mpr (hs h).2
  apply (restr_eq_restr (le_top : W ≤ ⊤) hW).mp _ x hx'
  rw [← ddbar_restr, ← ddbar_restr, e]

/-- Splice a local potential onto a global one, without disturbing the latter
near the closed set `J`. Only the value of the curvature at `K` is prescribed. -/
private theorem splice {K J : Set Y} (hk : IsCompact K) (hj : IsClosed J)
    (dis : Disjoint K J) {U : Opens Y} (sub : K ⊆ U)
    {u : Form Y U} (du : u.HasDeg 0) (ru : bar u = u)
    {v : Form Y} (dv : v.HasDeg 0) (rv : bar v = v) :
    ∃ w : Form Y, w.HasDeg 0 ∧ bar w = w ∧
      (∀ x ∈ K, (ddbar w).EqAt (ddbar u) x) ∧ ∀ x ∈ J, (ddbar w).EqAt (ddbar v) x := by
  obtain ⟨b,hb,ts,_,_,eq⟩ := exists_bump_compact hk
    ((U.isOpen.inter hj.isOpen_compl).mem_nhdsSet.mpr
      (fun _ h => ⟨sub h, Set.disjoint_left.mp dis h⟩))
  let f (x : Y) := (b x : ℂ) * (u.value x - v.value x) + v.value x
  have hf : SmoothOn f (⊤ : Opens Y) := by
    intro x hx
    by_cases h : x ∈ tsupport b
    · exact ((hb x).ofReal.mul ((u.smoothOn_value (ts h).1).sub
        (v.smoothOn_value hx))).add (v.smoothOn_value hx)
    · refine (v.smoothOn_value hx).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      simp [f, hy]
  let w : Form Y := ofFun f hf
  have dw : w.HasDeg 0 := hasDeg_ofFun hf
  have ew (x : Y) : w.value x = f x := value_ofFun (show x ∈ (⊤ : Opens Y) from trivial)
  refine ⟨w,dw,?_,?_,?_⟩
  · apply dw.bar.ext dw
    intro x _
    rw [value_bar, ew]
    unfold f
    rw [map_add,map_mul,map_sub,Complex.conj_ofReal,← value_bar,← value_bar,ru,rv]
  · intro x hx
    apply ddbar_eqAt_of_value du dw (sub hx)
    filter_upwards [eventually_nhdsSet_iff_forall.mp eq x hx] with y hy
    simp [ew,f,hy]
  · intro x hx
    have off : x ∉ tsupport b := fun h => (ts h).2 hx
    apply ddbar_eqAt_of_value dv dw trivial
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with y hy
    simp [ew,f,hy]

/-- A componentwise frame is enough; no single frame or potential covering
all the components is needed. The resulting function is smooth on all of `Y`. -/
theorem potential_on_components {K : Set Y} (hk : IsCompact K)
    {F : Frames Y} {ζ : Form Y} (g : F.HasMetric ζ)
    (hf : ∀ x : K, ∃ f, ∀ y ∈ connectedComponent x, F.frame f y.val) :
    ∃ w : Form Y, w.HasDeg 0 ∧ bar w = w ∧ ∀ x ∈ K, (ddbar w).EqAt ζ x := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  choose f ef using hf
  have ex (x : K) := clopen_of_component x
    ((F.dom (f x)).isOpen.preimage continuous_subtype_val) (ef x)
  choose V hx hc sub using ex
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover V
    (fun x _ => (hc x).isOpen.mem_nhds (hx x))
  have patch (s : Finset K) : ∃ w : Form Y, w.HasDeg 0 ∧ bar w = w ∧
      ∀ y ∈ ⋃ x ∈ s, V x, (ddbar w).EqAt ζ y.val := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,hasDeg_zero _,map_zero _,by simp⟩
    | @insert x s _ ih =>
      obtain ⟨v,dv,rv,ev⟩ := ih
      let T := ⋃ y ∈ s, V y
      have hT : IsClopen T := isClopen_biUnion_finset fun y _ => hc y
      let U := F.dom (f x)
      obtain ⟨u,hu,eu⟩ := g.choose_spec.local_on (U := U) (f := f x) (fun _ h => h)
      have hd : Disjoint (Subtype.val '' (V x \ T)) (Subtype.val '' T) := by
        rw [Set.disjoint_left]
        rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
        exact ha.2 (Subtype.val_injective e ▸ hb)
      obtain ⟨w,dw,rw',hw,hw'⟩ := splice
        (((hc x).diff hT).isClosed.isCompact.image continuous_subtype_val)
        (hT.isClosed.isCompact.image continuous_subtype_val).isClosed hd
        (U := U) (by rintro _ ⟨y,hy,rfl⟩; exact sub x hy.1) hu.deg hu.real dv rv
      refine ⟨w,dw,rw',?_⟩
      rw [Finset.set_biUnion_insert]
      intro y hy
      by_cases h : y ∈ T
      · exact (hw' _ ⟨_,h,rfl⟩).trans (ev _ h)
      have hy' := hy.resolve_right h
      have ew := hw _ ⟨y,⟨hy',h⟩,rfl⟩
      rw [eu] at ew
      exact ew.trans (restr_eqAt le_top ζ (sub x hy'))
  obtain ⟨w,dw,rw',ew⟩ := patch t
  exact ⟨w,dw,rw',fun x hx' => ew ⟨x,hx'⟩ (ht trivial)⟩

/-- The compact locus where the initially given metric may be degenerate. -/
def degeneracy (η : Form Y) : Set Y := {x | ¬ StrictAt η x}

variable [CompactSpace Y] {η : Form Y} {A : HolLine Y}

/-- On each connected component of the degeneracy locus we need a single
frame of a positive auxiliary line. Only the original metric is used away
from that locus in the null-vector test. -/
theorem strict_powers_of_framed_components (h : (frames A).HasMetric η)
    (p : Semipositive η) {F : Frames Y} {τ : KForm Y} (g : F.HasMetric τ.form)
    (hf : ∀ x : degeneracy η, ∃ f, ∀ y ∈ connectedComponent x, F.frame f y.val) :
    ∃ w : Form Y, w.HasDeg 0 ∧ bar w = w ∧ ∀ᶠ n : ℕ in atTop,
      (frames (A ^ n)).HasMetric ((n : ℂ) • η + ddbar w) ∧ Strict ((n : ℂ) • η + ddbar w) := by
  have hk : IsCompact (degeneracy η) := (isOpen_strictAt η).isClosed_compl.isCompact
  obtain ⟨w,dw,rw',ew⟩ := potential_on_components hk g hf
  have h0 := (metric_pow h 0).shift dw rw'
  rw [Nat.cast_zero,zero_smul,zero_add] at h0
  have q (x : Y) : PositiveOnNullAt η (ddbar w) x := by
    by_cases hx : StrictAt η x
    · exact hx.onNull _
    apply StrictAt.onNull_right
    obtain ⟨n,e,he⟩ := CManifold.exists_dim x
    refine ⟨n,e,he,?_⟩
    rw [(eqAt_chart e he).mp (ew x hx)]
    exact posCone_of (strict_kform τ e _ (e.map_source he))
  refine ⟨w,dw,rw',?_⟩
  filter_upwards [strict_of_positiveOnNull h.choose_spec.curvature h0.choose_spec.curvature p q]
    with n hn
  exact ⟨(metric_pow h n).shift dw rw',hn⟩
end LocalCorrection

section Thin
variable {k : Type} [Field k] (X : SchFT k) [Smooth X.π] [IsProjective X.π]
  (s : (Sp k).pt ℂ) {L : X.X.Line} {A : HolLine (X.pt s)} {η : Form (X.pt s)}

theorem ample_of_framed_components (e : (X.holLine s L).Isomorphic A)
    (h : (frames A).HasMetric η) (p : Semipositive η)
    {F : Frames (X.pt s)} {τ : KForm (X.pt s)} (g : F.HasMetric τ.form)
    (hf : ∀ x : degeneracy η, ∃ f, ∀ y ∈ connectedComponent x, F.frame f y.val) :
    L.IsAmple := by
  obtain ⟨_,_,_,hp⟩ := strict_powers_of_framed_components h p g hf
  obtain ⟨n,hn,hm,hs⟩ := ((eventually_gt_atTop 0).and hp).exists
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  apply (LineBundle.isAmple_pow_iff hn).mp
  apply ample_of_iso_strict X s _ hm hs
  rw [map_pow]
  exact e.pow n

/-- No positive line, frame, potential or metric correction has to be supplied
if the degeneracy locus is totally disconnected. -/
theorem ample_of_totallyDisconnected (e : (X.holLine s L).Isomorphic A)
    (h : (frames A).HasMetric η) (p : Semipositive η)
    (hd : IsTotallyDisconnected (degeneracy η)) : L.IsAmple := by
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨ω,hω⟩ := FS.reference (ι := ι)
  obtain ⟨_,g⟩ := FS_properties X s i hω
  apply ample_of_framed_components X s e h p g
  have : TotallyDisconnectedSpace (degeneracy η) := totallyDisconnectedSpace_subtype_iff.mpr hd
  intro x
  rw [connectedComponent_eq_singleton]
  simpa only [Set.forall_mem_singleton] using
    (frames (X.holLine s (i.lineMap (PSpace.O1 ι)))).cover x.val

theorem big_of_totallyDisconnected [IsIntegral X.X]
    (h : (frames (X.holLine s L)).HasMetric η) (p : Semipositive η)
    (hd : IsTotallyDisconnected (degeneracy η)) : Big L :=
  (ample_of_totallyDisconnected X s (.refl _) h p hd).big

/-- In particular a finite or countable exceptional set is allowed, in every
dimension. There is no hypothesis on the size of the positive eigenvalues. -/
theorem big_of_countable_degeneracy [IsIntegral X.X]
    (h : (frames (X.holLine s L)).HasMetric η) (p : Semipositive η)
    (hd : (degeneracy η).Countable) : Big L := by
  let := metrizableSpaceMetric (X.pt s)
  exact big_of_totallyDisconnected X s h p hd.isTotallyDisconnected
end Thin

section FixedTwist
open scoped ComplexOrder
variable {Y : Type} [TopologicalSpace Y] [Plots Y]

/-- No topology on the global form algebra is needed. -/
private theorem continuous_power_test (η ζ : Form Y) (d : ℕ) (T : Form Y →ₗ[ℂ] ℂ) :
    Continuous (fun t : ℝ => T ((η + (t : ℂ) • ζ) ^ d)) := by
  induction d generalizing T with
  | zero => simpa only [pow_zero] using (continuous_const (X := ℝ) (y := T 1))
  | succ d ih =>
    simp only [pow_succ, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
    exact (ih (T.comp (LinearMap.mulRight ℂ η))).add
      (Complex.continuous_ofReal.mul (ih (T.comp (LinearMap.mulRight ℂ ζ))))

variable [CManifold Y] [T2Space Y] [CompactSpace Y]

/-- A single strictly positive leading coefficient works for every fixed
perturbation. Only the starting exponent depends on that perturbation. -/
theorem integral_growth {η : Form Y} {d : ℕ} (hi : 0 < manifoldIntegral (η ^ d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ : Form Y, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ d < (manifoldIntegral (((n : ℂ) • η + ζ) ^ d)).re := by
  obtain ⟨c,hc,hu⟩ := exists_between (Complex.pos_iff.mp hi).1
  refine ⟨c,hc,fun ζ => ?_⟩
  let F (t : ℝ) := (manifoldIntegral ((η + (t : ℂ) • ζ) ^ d)).re
  have cF : Continuous F := Complex.continuous_re.comp (continuous_power_test η ζ d _)
  have h0 : c < F 0 := by simpa only [F,Complex.ofReal_zero,zero_smul,add_zero] using hu
  have lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (cF.continuousAt.eventually (lt_mem_nhds h0)),
    eventually_gt_atTop 0] with n hn hn'
  have fact : (n : ℂ) • η + ζ = ((n : ℝ) : ℂ) • (η + (↑((n : ℝ)⁻¹) : ℂ) • ζ) := by
    rw [smul_add, smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn'.ne'), one_smul]
  rw [fact, smul_pow, map_smul, smul_eq_mul, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, mul_comm c]
  exact mul_lt_mul_of_pos_left hn (pow_pos (Nat.cast_pos.mpr hn') _)

/-- In arbitrary dimension, under the one-point hypothesis alone, actual metrics
on `L^n / M` have top integral of order at least `n^d`, uniformly in the
leading constant. This does not claim these metrics are everywhere positive. -/
theorem integral_growth_div_of_strictAt {k : Type} [Field k] [IsAlgClosed k]
    (X : SchFT k) [Smooth X.π] [IsProjective X.π] [IsIntegral X.X]
    (s : (Sp k).pt ℂ) {L : X.X.Line} {η : Form (X.pt s)}
    (h : (frames (X.holLine s L)).HasMetric η) (p : Semipositive η)
    {x : X.pt s} (hx : StrictAt η x) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : X.X.Line, ∃ ζ : Form (X.pt s),
      (frames (X.holLine s M)).HasMetric ζ ∧ ∀ᶠ n : ℕ in atTop,
      (frames (X.holLine s (L ^ n / M))).HasMetric ((n : ℂ) • η - ζ) ∧
      c * (n : ℝ) ^ cdim x < (manifoldIntegral (((n : ℂ) • η - ζ) ^ cdim x)).re := by
  have : PreconnectedSpace (X.pt s) := (X.preconnected_complex_pt_iff s).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := X.pt s))).mpr cdim_eventually
  have hd : PureDim (X.pt s) (cdim x) := fun y => hasDim_iff.mpr
    (loc.apply_eq_of_preconnectedSpace y x)
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨ω,_⟩ := FS.reference (ι := ι)
  obtain ⟨c,hc,he⟩ := integral_growth
    (integral_pow_pos_of_strictAt hd (kform X s i ω) h.choose_spec.curvature p hx)
  refine ⟨c,hc,fun M => ?_⟩
  obtain ⟨ζ,_,g⟩ := (frames (X.holLine s M)).metric
  refine ⟨ζ,g,?_⟩
  filter_upwards [he (-ζ)] with n hn
  rw [sub_eq_add_neg, map_div, map_pow, div_eq_mul_inv]
  exact ⟨metric_mul (metric_pow h n) (inverse g),hn⟩
end FixedTwist

end Positive.Active.Deng.SmoothMetric
end
