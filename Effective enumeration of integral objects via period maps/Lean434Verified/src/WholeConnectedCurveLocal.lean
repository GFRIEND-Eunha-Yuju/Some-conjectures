import WholeConnectedBridge
import FinitePatchShrink

/-! # Local curve tests on the original complex atlas

The chart of a projection need not meet every orbit, be saturated, or even
be an open immersion.  It is enough to lift the point being tested to a
smooth chart.  Descent on its open image in the coarse window precedes
shrinking: the full inverse image of the smaller window need not factor
through the chart.  In particular no extension over a singular atlas is used.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.EffectiveVojta Q478.External Q478.Cover Q478.Cover.BoundaryInertia
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open scoped Classical ENat TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v i
namespace Positive.Whole.ConnectedCurve
open OrderComparison TransverseOrders PathGeneration.LocalSystem BoundaryDetection Resolved

/-! ## Translation coordinates from a regular differential -/
namespace Differential
open Filter Topology Set Metric LogPullback CurvePeriod
variable {Y : SchFT ℂ}

/-- Compare the one-dimensional determinant trivialization in *every*
coordinate. The functional is constructed from the actual algebraic form. -/
private theorem coefficient (h : SmoothN Y.π 1) (s : Y.X.Raw) (x : Y.ratPt) (v : Tg x) :
    ∃ c : ℂ, ∀ t : Y.X.Os x.val.support,
      c * x.val.evalOs (h.volume x.val.support (fun _ ↦ t)) =
        x.val.eval s * Y.π.tgToTangent x v t := by
  let p := x.val.support
  let A := Y.X.Os p
  let B := (Sp ℂ).Os (Y.π p)
  let : Algebra B A := (Y.π.mapOs p).toAlgebra
  let : Algebra A ℂ := x.val.evalOs.toAlgebra
  let e := Diff.relEquiv (A := B) (B := A) (LogSch.unitsMap_strict Y.π p)
  let w := (RingHom.Tangent.cotangentEquiv B A ℂ).symm (Y.π.tgToTangent x v)
  let L : (cotangent Y.π).stalk p →ₗ[A] ℂ := w.comp e.symm.toLinearMap
  have dL (t : A) : L (cotangent.dx Y.π p t) = Y.π.tgToTangent x v t := by
    have ht : e (KaehlerDifferential.D B A t) = cotangent.dx Y.π p t :=
      Diff.relEquiv_D (A := B) (B := A) (LogSch.unitsMap_strict Y.π p) t
    rw [← ht,show L (e _) = w (KaehlerDifferential.D B A t) from congrArg w (e.symm_apply_apply _),
      ← RingHom.Tangent.cotangentEquiv_apply]
    exact DFunLike.congr_fun ((RingHom.Tangent.cotangentEquiv B A ℂ).apply_symm_apply _) t
  obtain ⟨z,hz⟩ := h.exists_chart p
  let b := cotangent.basis hz
  have hv : x.val.evalOs (h.volume p z) ≠ 0 := ((h.volume_chart hz).map _).ne_zero
  refine ⟨x.val.eval s * L (b 0) / x.val.evalOs (h.volume p z),fun t ↦ ?_⟩
  let r := b.repr (cotangent.dx Y.π p t) 0
  have ht : cotangent.dx Y.π p t = r • b 0 := by
    simpa [r] using (b.sum_repr (cotangent.dx Y.π p t)).symm
  have he : h.volume p (fun _ ↦ t) = r * h.volume p z := by
    change h.cot.volume p (fun _ ↦ cotangent.dx Y.π p t) = _
    rw [ht]
    have eq : (fun _ : Fin 1 ↦ b 0) = cotangent.dx Y.π p ∘ z := by
      funext i
      rw [Subsingleton.elim i 0]
      exact cotangent.basis_apply hz 0
    have hmul := (h.cot.volume p).map_smul_univ (fun _ ↦ r) (fun _ ↦ b 0)
    simp only [Fin.prod_univ_one,smul_eq_mul] at hmul
    exact hmul.trans (congrArg (fun f ↦ r * h.cot.volume p f) eq)
  rw [← dL,ht,map_smul,he,map_mul]
  change _ = x.val.eval s * (x.val.evalOs r * L (b 0))
  field_simp

/-- The derivative of a primitive is prescribed by the form, regardless of
which algebraic coordinate was used to construct the primitive. -/
private def Primitives (ω : ∀ x : Y.ratPt, Tg x → ℂ) : Prop :=
  ∀ x, ∃ t : Y.ratPt → ℂ, HolIsoAt t x ∧ ∀ᶠ y in 𝓝 x, ∀ v : Tg y, v.eval t = ω y v

private theorem local_integral (f : ℂ → ℂ) (a : ℂ) (hf : HolAt f a) (hn : f a ≠ 0) :
    ∃ g : ℂ → ℂ, HolIsoAt g a ∧ ∀ᶠ z in 𝓝 a, HasDerivAt g (f z) z := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hf.eventually
  have di : DifferentiableOn ℂ f (ball a r) := fun z hz ↦
    (show HolAt f z from sub hz).analyticAt.differentiableAt.differentiableWithinAt
  obtain ⟨g,_,dg⟩ := di.isExactOn_ball.with_val_at a 0
  refine ⟨g,?_,(eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono dg⟩
  refine HolIsoAt.of_fderiv_bijective (holAt_of_analyticAt (DifferentiableOn.analyticAt
    (fun z hz ↦ (dg z hz).differentiableAt.differentiableWithinAt) (ball_mem_nhds _ hr))) ?_
  rw [(dg a (mem_ball_self hr)).hasFDerivAt.fderiv]
  change Function.Bijective (fun z : ℂ ↦ z * f a)
  exact ⟨fun _ _ e ↦ mul_right_cancel₀ hn e,fun z ↦ ⟨z / f a,div_mul_cancel₀ z hn⟩⟩

private theorem primitives_of_units (h : SmoothN Y.π 1) (s : Y.X.Raw)
    (hs : (canonical Y.π).Reg s) (hu : ∀ p, IsUnit (s p)) :
    ∃ ω : ∀ x : Y.ratPt, Tg x → ℂ, Primitives ω := by
  choose ω hω using coefficient h s
  refine ⟨ω,fun x ↦ ?_⟩
  obtain ⟨z,hz⟩ := h.exists_chart x.val.support
  obtain ⟨a,ha,ea⟩ := Y.X.exists_regAt (z 0)
  have c : Y.π.Chart x.val.support (fun _ : Fin 1 ↦ a x.val.support) := by
    rw [show (fun _ : Fin 1 ↦ a x.val.support) = z from funext fun i ↦ by rw [Subsingleton.elim i 0,ea]]
    exact hz
  let t (y : Y.ratPt) := y.val.eval a
  have ht : HolIsoAt t x := by
    have hv : HolIsoAt (fun z : Cn 1 ↦ z 0) (fun _ ↦ t x) := by
      refine ⟨regAt_apply 0,fun w _ ↦ w,regAt_pi.mpr (fun _ ↦ regAt_id),?_,Eventually.of_forall fun _ ↦ rfl⟩
      exact Eventually.of_forall fun y ↦ funext fun i ↦ congrArg y (Subsingleton.elim 0 i)
    exact hv.comp (c.holIsoAt_an (x := x) (fun _ ↦ a) (fun _ ↦ ha))
  let b : Y.X.Raw := fun p ↦ h.volume p (fun _ ↦ a p)
  have hb : (canonical Y.π).RegAt x.val.support b :=
    h.cot.regAt_volume (fun _ : Fin 1 ↦ cotangent.regAt_dx Y.π ha)
  have bu : IsUnit (b x.val.support) := h.volume_chart c
  let u := LineBundle.unitize b
  let r : Y.X.Raw := ↑u⁻¹ * s
  have hr : Y.X.RegAt x.val.support r := (hb.unitize bu).frame_iff'.mp (hs _)
  let f (y : Y.ratPt) := y.val.eval r
  have hf : HolAt f x := Y.π.regAt_eval hr
  have er : (u : Y.X.Raw) * r = s := by unfold r; rw [← mul_assoc,Units.mul_inv,one_mul]
  have nf : f x ≠ 0 := by
    have he : IsUnit (u.val x.val.support * r x.val.support) := by
      change IsUnit ((u.val * r) x.val.support)
      rw [er]; exact hu _
    exact ((isUnit_of_mul_isUnit_right he).map x.val.evalOs).ne_zero
  obtain ⟨q,hq,qt,_⟩ := ht.exists_inverse
  obtain ⟨g,hg,dg⟩ := local_integral (f ∘ q) (t x) (RegAt.comp (by rwa [show q (t x) = x from qt.eq_of_nhds]) hq)
    (by rwa [Function.comp_apply,show q (t x) = x from qt.eq_of_nhds])
  refine ⟨g ∘ t,hg.comp ht,?_⟩
  have cont : Continuous (fun y : Y.ratPt ↦ y.val.support) := Scheme.pt.continuous_support.comp continuous_subtype_val
  filter_upwards [ht.holAt.continuousAt.tendsto.eventually dg,qt,ht.eventually,
    ht.holAt.continuousAt.tendsto.eventually hg.holAt.eventually,
    cont.continuousAt.tendsto.eventually (hb.eventually_isUnit bu),
    cont.continuousAt.tendsto.eventually ha.eventually] with y dy qy ty gy uy ay
  intro v
  have e := hω y v (a y.val.support)
  have re : y.val.eval s = y.val.eval b * f y := by
    change y.val.evalOs (s _) = y.val.evalOs (b _) * y.val.evalOs (r _)
    rw [← map_mul,← LineBundle.unitize_apply uy]; exact (congrArg y.val.evalOs (congrFun er _)).symm
  have de : Y.π.tgToTangent y v (a y.val.support) = v.eval t := Y.π.tgToTangent_raw v ay
  rw [de,re] at e
  change ω y v * y.val.eval b = _ at e
  have cy : q (t y) = y := qy
  rw [Function.comp_apply,cy] at dy
  have ev : v.eval (g ∘ t) = fderiv ℂ g (t y) (v.eval t) := by
    rw [← dHol_eval ty.holAt v gy, Tg.eval_eq _ gy, ← derHol_scalar]
    rfl
  rw [ev,dy.hasFDerivAt.fderiv]
  change v.eval t * f y = ω y v
  apply mul_right_cancel₀ (show y.val.eval b ≠ 0 from (uy.map y.val.evalOs).ne_zero)
  rw [e]; ring

variable {ω : ∀ x : Y.ratPt, Tg x → ℂ}

private def Runs (ω : ∀ x : Y.ratPt, Tg x → ℂ) (f : ℂ → Y.ratPt) (z : ℂ) : Prop :=
  HolAt f z ∧ ω (f z) (dHol f z (tgDirection z 1)) = 1

private theorem rate_iff {t : Y.ratPt → ℂ} {f : ℂ → Y.ratPt} {z : ℂ} (hf : HolAt f z)
    (ht : HolAt t (f z)) (he : ∀ v : Tg (f z), v.eval t = ω (f z) v) :
    Runs ω f z ↔ HasDerivAt (t ∘ f) 1 z := by
  have d := (ht.comp hf).analyticAt.differentiableAt.hasDerivAt
  unfold Runs
  rw [and_iff_right hf,← he,dHol_eval hf _ ht,tgDirection_eval _ (ht.comp hf),fderiv_apply_one_eq_deriv]
  exact ⟨fun h ↦ h ▸ d,fun h ↦ h.deriv⟩

/-- Once two trajectories meet, a common primitive makes their difference
constant. Only local coordinates at the meeting point are needed. -/
private theorem unique (h : Primitives ω) {f g : ℂ → Y.ratPt} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ ball (0 : ℂ) r, Runs ω f z) (hg : ∀ z ∈ ball (0 : ℂ) r, Runs ω g z)
    (e : f 0 = g 0) : EqOn f g (ball (0 : ℂ) r) := by
  let U := {z : ℂ | f z = g z}
  have op (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) (ez : f z = g z) : z ∈ interior U := by
    obtain ⟨t,ht,he⟩ := h (f z)
    obtain ⟨p,_,pt,_⟩ := ht.exists_inverse
    have ft := (hf z hz).1.continuousAt.tendsto
    have gt : Tendsto g (𝓝 z) (𝓝 (f z)) := by rw [ez]; exact (hg z hz).1.continuousAt.tendsto
    let d (w : ℂ) := t (f w) - t (g w)
    have loc : ∀ᶠ w in 𝓝 z, HasDerivAt d 0 w := by
      filter_upwards [isOpen_ball.mem_nhds hz,ft.eventually he,gt.eventually he,
        ft.eventually ht.holAt.eventually,gt.eventually ht.holAt.eventually] with w hw ef eg tf tg
      have df := (rate_iff (hf w hw).1 tf ef).mp (hf w hw)
      have dg := (rate_iff (hg w hw).1 tg eg).mp (hg w hw)
      have a := df.sub dg
      rw [sub_self] at a
      exact a
    obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp loc
    have de (w) (hw : w ∈ ball z s) : HasDerivAt d 0 w := sub hw
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [ball_mem_nhds z hs,ft.eventually pt,gt.eventually pt] with w hw fw gw
    have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z s).isPreconnected (f := d)
      (fun u hu ↦ (de u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ (de u hu).deriv)
      hw (mem_ball_self hs)
    have et : t (f w) = t (g w) := sub_eq_zero.mp (eq.trans (by simp [d,ez]))
    exact (show p (t (f w)) = f w from fw).symm.trans ((congrArg p et).trans gw)
  have cov : ball (0 : ℂ) r ⊆ interior U ∪ interior Uᶜ := by
    intro z hz
    by_cases eq : f z = g z
    · exact Or.inl (op z hz eq)
    have ct := (hf z hz).1.continuousAt.prodMk (hg z hz).1.continuousAt
    have hd : (f z,g z) ∈ (Set.diagonal Y.ratPt)ᶜ := eq
    exact Or.inr (mem_interior_iff_mem_nhds.mpr
      (ct.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hd)))
  intro z hz
  by_contra ne
  have hi : z ∈ interior Uᶜ := (cov hz).resolve_left (fun a ↦ ne (show z ∈ U from interior_subset a))
  obtain ⟨w,_,a,b⟩ := (convex_ball (0 : ℂ) r).isPreconnected _ _ isOpen_interior isOpen_interior cov
    ⟨0,mem_ball_self hr,op _ (mem_ball_self hr) e⟩ ⟨z,hz,hi⟩
  exact (interior_subset b) (interior_subset a)

private def Good (ω : ∀ x : Y.ratPt, Tg x → ℂ) (t : Y.ratPt → ℂ) (p : ℂ → Y.ratPt)
    (a : ℂ) : Prop := HolAt p a ∧ HolAt t (p a) ∧ (∀ v : Tg (p a), v.eval t = ω (p a) v) ∧
      t ∘ p =ᶠ[𝓝 a] id

private def Box (ω : ∀ x : Y.ratPt, Tg x → ℂ) (r : ℝ) (t : Y.ratPt → ℂ)
    (p : ℂ → Y.ratPt) (y : Y.ratPt) : Prop := HolAt t y ∧ p (t y) = y ∧
      ∀ z ∈ ball (0 : ℂ) r, Good ω t p (t y + z)

/-- Compactness gives one positive time radius for all starting points,
with a fixed formula working on a neighbourhood of each point. -/
private theorem uniform [CompactSpace Y.ratPt] (h : Primitives ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Y.ratPt, ∃ t p, ∀ᶠ w in 𝓝 y, Box ω r t p w := by
  let P (r : ℝ) (y : Y.ratPt) := ∃ t p, ∀ᶠ w in 𝓝 y, Box ω r t p w
  have localP (x : Y.ratPt) (_ : x ∈ univ) : ∀ᶠ a : ℝ × Y.ratPt in 𝓝 (0,x), P a.1 a.2 := by
    obtain ⟨t,ht,he⟩ := h x
    obtain ⟨p,hp,pt,tp⟩ := ht.exists_inverse
    have cp : Tendsto p (𝓝 (t x)) (𝓝 x) := by
      simpa only [show p (t x) = x from pt.eq_of_nhds] using hp.continuousAt.tendsto
    have hg : ∀ᶠ a in 𝓝 (t x), Good ω t p a := by
      filter_upwards [hp.eventually,cp.eventually ht.holAt.eventually,cp.eventually he,
        eventually_eventually_nhds.mpr tp] with a ha hb hc hd
      exact ⟨ha,hb,hc,hd⟩
    have sum : Tendsto (fun a : ℂ × Y.ratPt ↦ t a.2 + a.1) (𝓝 (0,x)) (𝓝 (t x)) := by
      have ct : ContinuousAt (fun a : ℂ × Y.ratPt ↦ t a.2 + a.1) (0,x) :=
        (ht.holAt.continuousAt.comp continuous_snd.continuousAt).add continuous_fst.continuousAt
      have tt := ct.tendsto
      rw [add_zero] at tt
      exact tt
    have u := sum.eventually hg
    rw [nhds_prod_eq] at u
    obtain ⟨A,hA,B,hB,hab⟩ := eventually_prod_iff.mp u
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hA
    have hy : ∀ᶠ y in 𝓝 x, Box ω r t p y := by
      filter_upwards [ht.holAt.eventually,pt,hB] with y ty py by'
      exact ⟨ty,py,fun _ hz ↦ hab (sub hz) by'⟩
    rw [nhds_prod_eq]
    apply eventually_prod_iff.mpr
    refine ⟨fun s ↦ s < r,gt_mem_nhds hr,_,eventually_eventually_nhds.mpr hy,?_⟩
    intro s hs y hy
    refine ⟨t,p,?_⟩
    filter_upwards [hy] with w hw
    exact ⟨hw.1,hw.2.1,fun z hz ↦ hw.2.2 z (ball_subset_ball hs.le hz)⟩
  have all := isCompact_univ.eventually_forall_of_forall_eventually (P := P) localP
  obtain ⟨r,hall,hr⟩ := ((all.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and
    (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨r,hr,fun y ↦ hall y trivial⟩

private theorem translated {t : Y.ratPt → ℂ} {p : ℂ → Y.ratPt} {a z : ℂ}
    (h : Good ω t p (a + z)) : Runs ω (fun w ↦ p (a+w)) z := by
  have ha : HolAt (fun w : ℂ ↦ a+w) z := regAt_const.add regAt_id
  apply (rate_iff (h.1.comp ha) h.2.1 h.2.2.1).mpr
  exact (hasDerivAt_id' z).const_add a |>.congr_of_eventuallyEq
    (ha.continuousAt.tendsto.eventually h.2.2.2)

/-- Glue the local translations without postulating any global group law.
The same formula works for nearby starting points because of uniqueness. -/
private theorem flow [CompactSpace Y.ratPt] (h : Primitives ω) :
    ∃ (r : ℝ) (M : ℂ → Y.ratPt → Y.ratPt), 0 < r ∧ (∀ x, M 0 x = x) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ x, HolAt (fun w : ℂ × Y.ratPt ↦ M w.1 w.2) (z,x)) ∧
      (∀ z ∈ ball (0 : ℂ) r, M (z/2) ∘ M (z/2) = M z) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ x, M z x = x → z = 0 := by
  obtain ⟨r,hr,a⟩ := uniform h
  choose t p hp using a
  have box (x) := (hp x).self_of_nhds
  let M (z : ℂ) (x : Y.ratPt) := p x (t x x + z)
  have zero (x) : M 0 x = x := by rw [show M 0 x = p x (t x x + 0) from rfl,add_zero,(box x).2.1]
  have run (x : Y.ratPt) (z) (hz : z ∈ ball (0 : ℂ) r) : Runs ω (fun w ↦ M w x) z :=
    translated ((box x).2.2 z hz)
  refine ⟨r,M,hr,zero,?_,?_,?_⟩
  · intro z hz x
    have ht : HolAt (fun w : ℂ × Y.ratPt ↦ t x w.2 + w.1) (z,x) :=
      ((box x).1.comp (f := Prod.snd) regAt_snd).add regAt_fst
    refine (((box x).2.2 z hz).1.comp (f := fun w : ℂ × Y.ratPt ↦ t x w.2 + w.1) ht).congr ?_
    have c₂ : ContinuousAt (@Prod.snd ℂ Y.ratPt) (z,x) := continuous_snd.continuousAt
    have c₁ : ContinuousAt (@Prod.fst ℂ Y.ratPt) (z,x) := continuous_fst.continuousAt
    filter_upwards [c₂.tendsto.eventually (hp x),c₁.preimage_mem_nhds (isOpen_ball.mem_nhds hz)]
      with w hw hzw
    exact unique h hr (f := fun u ↦ p x (t x w.2 + u)) (fun u hu ↦ translated (hw.2.2 u hu))
      (run w.2) (by rw [add_zero,hw.2.1,zero]) hzw
  · intro z hz
    funext x
    rw [mem_ball,dist_zero_right] at hz
    have hz' : z/2 ∈ ball (0 : ℂ) (r/2) := by
      rw [mem_ball,dist_zero_right,norm_div,Complex.norm_ofNat]; linarith
    let g (w : ℂ) := p x (t x x + z/2 + w)
    have rg (w) (hw : w ∈ ball (0 : ℂ) (r/2)) : Runs ω g w := by
      have sub : z/2 + w ∈ ball (0 : ℂ) r := by
        rw [mem_ball,dist_zero_right] at hz' hw ⊢
        exact (norm_add_le _ _).trans_lt (by linarith)
      apply translated (t := t x)
      rw [add_assoc]; exact (box x).2.2 _ sub
    have e := unique h (half_pos hr) (f := fun w ↦ M w (M (z/2) x))
      (fun w hw ↦ run _ _ (ball_subset_ball (half_le_self hr.le) hw)) rg
      (by rw [zero]; simp [g,M]) hz'
    exact e.trans (by simp [g,M,add_assoc])
  · intro z hz x he
    have e : t x (M z x) = t x x + z := ((box x).2.2 z hz).2.2.2.eq_of_nhds
    rw [he] at e
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))

/-- Dyadic subdivision gives the entire trajectory. Each subdivision is
holomorphic jointly in successive times and positions; the chosen stopping
depth is immaterial on its open ball. -/
private theorem entire [CompactSpace Y.ratPt] (h : Primitives ω) (x : Y.ratPt) : EntireThrough Y x := by
  obtain ⟨r,M,hr,zero,hol,half,free⟩ := flow h
  let a (n : ℕ) (z : ℂ) := z / 2 ^ n
  let q (n : ℕ) (z : ℂ) := (M (a n z))^[2^n] x
  have reach (z : ℂ) : ∃ n, a n z ∈ ball (0 : ℂ) r := by
    have t := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℝ) by norm_num)).const_div_atTop ‖z‖
    obtain ⟨n,hn⟩ := (t.eventually_lt_const hr).exists
    exact ⟨n,by simpa [a,mem_ball] using hn⟩
  have stable (z : ℂ) (n : ℕ) (hz : a n z ∈ ball (0 : ℂ) r) (m : ℕ) (hm : n ≤ m) :
      a m z ∈ ball (0 : ℂ) r ∧ q m z = q n z := by
    induction m,hm using Nat.le_induction with
    | base => exact ⟨hz,rfl⟩
    | succ m _ ih =>
      have eq : a (m+1) z = a m z / 2 := by simp [a,pow_succ]; ring
      constructor
      · have h0 := ih.1
        rw [mem_ball,dist_zero_right] at h0 ⊢
        rw [eq,norm_div,Complex.norm_ofNat]; linarith
      · unfold q
        have he : (M (a m z / 2))^[2] = M (a m z) := half _ ih.1
        rw [eq,pow_succ',Function.iterate_mul,he]
        exact ih.2
  choose n hn using reach
  let P z := q (n z) z
  have agree (m z) (hz : a m z ∈ ball (0 : ℂ) r) : P z = q m z := by
    rcases le_total (n z) m with h | h
    · exact (stable z _ (hn z) m h).2.symm
    · exact (stable z m hz _ h).2
  have near (z) (hz : z ∈ ball (0 : ℂ) r) : P z = M z x := by
    simpa [q,a] using agree 0 z (by simpa [a] using hz)
  have P0 := (near 0 (mem_ball_self hr)).trans (zero x)
  refine ⟨P,?_,⟨0,P0⟩,?_⟩
  · intro z
    have ht : HolAt (a (n z)) z := holAt_of_analyticAt (by unfold a; fun_prop)
    have iter (m : ℕ) : HolAt (fun w ↦ (M (a (n z) w))^[m] x) z := by
      induction m with
      | zero => exact regAt_const
      | succ m ih =>
        simp only [Function.iterate_succ_apply']
        exact (hol _ (hn z) _).comp (f := fun w ↦ (a (n z) w,(M (a (n z) w))^[m] x)) (ht.prodMk ih)
    refine (iter (2 ^ n z)).congr ?_
    filter_upwards [ht.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hn z))] with w hw
    exact (agree (n z) w hw).symm
  · obtain ⟨z,hz,ne⟩ := (((eventually_mem_set.mpr (ball_mem_nhds (0 : ℂ) hr)).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).and (eventually_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    exact ⟨z,0,fun e ↦ ne (free z hz x ((near z hz).symm.trans (e.trans P0)))⟩

/-- No elliptic structure, analytic group, lattice or uniformization
hypothesis. A single nonzero regular differential on a degree-zero curve
supplies nonconstant entire curves through *all* points. -/
theorem entire_of_effective [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (dim : topologicalKrullDim Y.X = 1)
    (eff : OAI.NumberTheory.Vojta.Geometry.Eff (canonical Y.π))
    (dz : degree (canonical Y.π) = 0) (x : Y.ratPt) : EntireThrough Y x := by
  have h : SmoothN Y.π 1 := ⟨inferInstance,fun y ↦ by exact_mod_cast (Y.π.rdim_eq_dim y).trans dim⟩
  obtain ⟨s,hs,y,hy⟩ := eff
  have ne : s ≠ 0 := fun e ↦ hy.ne_zero (congrFun e y)
  have hu (p) : IsUnit (s p) := by
    by_contra hn
    have hp := (finiteZeros Y.π dim.le hs ne).pos p hn
    rw [degree_eq_zeros Y.π dim hs ne] at dz
    omega
  obtain ⟨ω,hw⟩ := primitives_of_units h s hs hu
  have := IsProjective.isProper Y.π
  have : CompactSpace Y.ratPt := Y.π.compactSpace_an (Sp.pt (RingHom.id ℂ))
  exact entire hw x

/-- One differential suffices at every degree, with no numerical test. -/
theorem lowShapes_of_effective [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (dim : topologicalKrullDim Y.X = 1)
    (eff : OAI.NumberTheory.Vojta.Geometry.Eff (canonical Y.π)) : LowShapes Y := by
  refine ⟨?_,entire_of_effective dim eff⟩
  intro neg
  obtain ⟨s,hs,y,hy⟩ := eff
  rw [degree_eq_zeros Y.π dim hs (fun e ↦ hy.ne_zero (congrFun e y))] at neg
  exact False.elim ((Int.natCast_nonneg _).not_gt neg)

/-- Pull the form to the actual sheet via the Jacobian, using one étale
point to guarantee that the Jacobian is not the zero section. -/
theorem pull_effective {Z : SchFT ℂ} [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π]
    [AlgebraicGeometry.IsIntegral Z.X] [Smooth Z.π] (p : Z ⟶ Y) (pt : ∃ x, p.hom.EtaleAt x)
    (dz : topologicalKrullDim Z.X = 1) (dy : topologicalKrullDim Y.X = 1)
    (eff : OAI.NumberTheory.Vojta.Geometry.Eff (canonical Y.π)) :
    OAI.NumberTheory.Vojta.Geometry.Eff (canonical Z.π) := by
  have h : SmoothN Y.π 1 := ⟨inferInstance,fun x ↦ by exact_mod_cast (Y.π.rdim_eq_dim x).trans dy⟩
  have k : SmoothN Z.π 1 := ⟨inferInstance,fun x ↦ by exact_mod_cast (Z.π.rdim_eq_dim x).trans dz⟩
  have := dominant_of_etale_point pt
  obtain ⟨x,hx⟩ := pt
  have jac : OAI.NumberTheory.Vojta.Geometry.Eff (canonical Z.π / p.hom.lineMap (canonical Y.π)) :=
    ⟨_,h.reg_jacobian k p.over,x,h.isUnit_jacobian k p.over hx⟩
  have m := jac.mul (eff.pull p.hom)
  rwa [div_mul_cancel] at m

/-- A nonconstant map need only exist on an irreducible open of the
projective curve. Compactify the graph, pull by its second projection and
descend by its first projection. There is no assumption that the map extends
or that a common compactification has been supplied. -/
theorem pull_on_open {Z U : SchFT ℂ} [AlgebraicGeometry.IsIntegral Z.X] [Smooth Z.π]
    [IsProjective Z.π] [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (dz : topologicalKrullDim Z.X = 1) (dy : topologicalKrullDim Y.X = 1)
    (v : U ⟶ Z) [IsOpenImmersion v.hom] [IrreducibleSpace U.X]
    (g : U ⟶ Y) [IsDominant g.hom]
    (eff : OAI.NumberTheory.Vojta.Geometry.Eff (canonical Y.π)) :
    OAI.NumberTheory.Vojta.Geometry.Eff (canonical Z.π) := by
  have : Smooth U.π := by rw [← v.over]; infer_instance
  have : IsQuasiProjective U.π := by
    rw [← v.over]
    have := IsProjective.isQuasiProjective Z.π
    exact IsQuasiProjective.comp_isImmersion ..
  let a := pullback.fst Z.π Y.π
  let b := pullback.snd Z.π Y.π
  have eq : a ≫ Z.π = b ≫ Y.π := pullback.condition
  have : IsProjective (a ≫ Z.π) := IsProjective.comp ..
  let A : SchFT ℂ := ⟨_,a ≫ Z.π⟩
  have : IsProjective A.π := inferInstanceAs (IsProjective (a ≫ Z.π))
  let t := pullback.lift v.hom g.hom (v.over.trans g.over.symm)
  have ta : t ≫ a = v.hom := pullback.lift_fst ..
  have tb : t ≫ b = g.hom := pullback.lift_snd ..
  let f : U ⟶ A := ⟨t,by change t ≫ a ≫ Z.π = _; rw [← Category.assoc,ta,v.over]⟩
  obtain ⟨W,w,r,h,hw,dense,hi,hs,hp,_,_⟩ := relative_pair f
  have wr : w.hom ≫ r.hom = t := congrArg SFT.Hom.hom h
  let q : W ⟶ Z := ⟨r.hom ≫ a,(Category.assoc ..).trans r.over⟩
  let p : W ⟶ Y := ⟨r.hom ≫ b,by rw [Category.assoc,← eq]; exact r.over⟩
  have wq : w.hom ≫ q.hom = v.hom := by
    change w.hom ≫ r.hom ≫ a = _
    rw [← Category.assoc,wr,ta]
  have : IsDominant (w.hom ≫ p.hom) := by
    change IsDominant (w.hom ≫ r.hom ≫ b)
    rw [← Category.assoc,wr,tb]; infer_instance
  have := IsDominant.of_comp w.hom p.hom
  have dw := (etale_dim w).symm.trans ((etale_dim v).trans dz)
  have pulled := pull_effective p (curve_etale_point p dw dy) dw dy eff
  have : IsDominant w.hom := ⟨dense⟩
  have : IsDominant v.hom := ⟨v.hom.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsProper (q.hom ≫ Z.π) := by rw [q.over]; exact IsProjective.isProper _
  have : IsProper q.hom := .of_comp _ Z.π
  have bir : Birat q.hom := Birat.of_dominant_section wq
  have hz : SmoothN Z.π 1 := ⟨inferInstance,fun x ↦ by exact_mod_cast (Z.π.rdim_eq_dim x).trans dz⟩
  have hw' : SmoothN W.π 1 := ⟨inferInstance,fun x ↦ by exact_mod_cast (W.π.rdim_eq_dim x).trans dw⟩
  have exc : EffExceptional q.hom (canonical W.π / q.hom.lineMap (canonical Z.π)) := by
    refine ⟨_,hz.reg_jacobian hw' q.over,fun y hy ↦ hz.isUnit_jacobian hw' q.over ?_⟩
    let V := isoLocus q.hom
    let i := (q.hom ⁻¹ᵁ V).ι
    have : Etale (i ≫ q.hom) := by
      rw [show i ≫ q.hom = (q.hom ∣_ V) ≫ V.ι from (morphismRestrict_ι _ _).symm]
      unfold V; infer_instance
    exact ((i ≫ q.hom).etaleAt ⟨y,hy⟩).of_open
  exact (exc.eff_iff (normal_of_smooth Z.π) bir).mp pulled

end Differential

/-- A test on an arbitrary irreducible open, with no generic finiteness,
bigness, group law, or extension required. Two distinct values suffice. -/
def OpenFormImage (X : SchFT ℂ) : Prop :=
  ∃ (Y : SchFT ℂ) (_ : AlgebraicGeometry.IsIntegral Y.X) (_ : Smooth Y.π) (_ : IsProjective Y.π),
    topologicalKrullDim Y.X = 1 ∧ OAI.NumberTheory.Vojta.Geometry.Eff (canonical Y.π) ∧
    ∃ (U : SchFT ℂ) (j : U ⟶ X) (_ : IsOpenImmersion j.hom) (_ : IrreducibleSpace U.X)
      (p : U ⟶ Y) (x y : U.X), p.hom x ≠ p.hom y

namespace OpenFormImage
variable {Z U : SchFT ℂ}

theorem along_open (j : U ⟶ Z) [IsOpenImmersion j.hom] (h : OpenFormImage U) : OpenFormImage Z := by
  obtain ⟨Y,hi,hs,hp,d,e,V,v,hv,hir,p,x,y,ne⟩ := h
  exact ⟨Y,hi,hs,hp,d,e,V,v ≫ j,inferInstanceAs (IsOpenImmersion (v.hom ≫ j.hom)),hir,p,x,y,ne⟩

theorem effective [AlgebraicGeometry.IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
    (dz : topologicalKrullDim Z.X = 1) (h : OpenFormImage Z) :
    OAI.NumberTheory.Vojta.Geometry.Eff (canonical Z.π) := by
  obtain ⟨Y,hi,hs,hp,d,e,V,v,hv,hir,p,x,y,ne⟩ := h
  have := HypothesisCut.OpenTarget.dominant_curve d.le p.hom ne
  exact Differential.pull_on_open dz d v p e

end OpenFormImage

section Descent
variable {A B Y : SchFT ℂ}

/-- Descend on the *image* of a smooth chart, not necessarily finite or
surjective. The fibre test uses only complex points of the original chart. -/
theorem descend_on_image [Smooth A.π] (d : A ⟶ B) [Smooth d.hom]
    (p : A ⟶ Y) [IsDominant p.hom]
    (same : ∀ x y : A.ratPt, d.pt x = d.pt y → p.pt x = p.pt y) :
    ∃ (V : SchFT ℂ) (j : V ⟶ B) (g : V ⟶ Y), IsOpenImmersion j.hom ∧
      Set.range j.hom = Set.range d.hom ∧ IsDominant g.hom ∧
      ∃ e : A ⟶ V, e ≫ j = d ∧ e ≫ g = p := by
  let U : B.X.Opens := ⟨Set.range d.hom, d.hom.isOpenMap.isOpen_range⟩
  have : IsSFT (U.ι ≫ B.π) := by constructor
  let V : SchFT ℂ := ⟨_, U.ι ≫ B.π⟩
  let j : V ⟶ B := ⟨U.ι, rfl⟩
  have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion U.ι)
  have hr : Set.range j.hom = Set.range d.hom := U.range_ι
  let e : A ⟶ V := ⟨IsOpenImmersion.lift j.hom d.hom hr.ge, by
    rw [← j.over, ← Category.assoc, IsOpenImmersion.lift_fac, d.over]⟩
  have he : e.hom ≫ j.hom = d.hom := IsOpenImmersion.lift_fac ..
  have ed : e ≫ j = d := SFT.Hom.ext he
  have : Surjective e.hom := by
    constructor
    intro v
    obtain ⟨a,ha⟩ := hr.le (Set.mem_range_self (f := j.hom) v)
    exact ⟨a,j.hom.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply,he,ha])⟩
  have : Smooth e.hom := by
    have : Smooth (e.hom ≫ j.hom) := by rw [he]; infer_instance
    exact Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x ↦
      ((e.hom ≫ j.hom).smoothAt x).of_comp (j.hom.etaleAt _)
  let a := pullback.fst e e
  let b := pullback.snd e e
  have sq : IsPullback a.hom b.hom e.hom e.hom := SFT.pullback_hom e e
  have : Smooth a.hom := MorphismProperty.of_isPullback (P := @Smooth) sq.flip inferInstance
  have : Smooth (pullback e e).π := by rw [← a.over]; infer_instance
  have := Smooth.isReduced (pullback e e).π
  have eq : a ≫ p = b ≫ p := by
    apply SFT.Hom.ext_ratPt
    intro x
    rw [SFT.pt_comp,SFT.pt_comp]
    apply same
    rw [← ed, SFT.pt_comp, SFT.pt_comp, ← SFT.pt_comp a, ← SFT.pt_comp b,
      show a ≫ e = b ≫ e from pullback.condition]
  have ker {S : Scheme.{0}} (x y : S ⟶ A.X) (h : x ≫ e.hom = y ≫ e.hom) :
      x ≫ p.hom = y ≫ p.hom := by
    have w : a.hom ≫ p.hom = b.hom ≫ p.hom := congrArg SFT.Hom.hom eq
    simpa only [← Category.assoc, sq.lift_fst, sq.lift_snd] using congrArg (sq.lift x y h ≫ ·) w
  let g := EffectiveEpi.desc e.hom p.hom ker
  have hg : e.hom ≫ g = p.hom := EffectiveEpi.fac ..
  have go : g ≫ Y.π = V.π := by rw [← cancel_epi e.hom, ← Category.assoc,hg,p.over,e.over]
  have : IsDominant (e.hom ≫ g) := by rw [hg]; infer_instance
  exact ⟨V,j,⟨g,go⟩,inferInstance,hr,IsDominant.of_comp e.hom g,e,ed,SFT.Hom.ext hg⟩

variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
attribute [local instance] FinitePatch.et FinitePatch.onto FinitePatch.fin FinitePatch.smT
  FinitePatch.inc FinitePatch.irr FinitePatch.qp FinitePatch.sm FinitePatch.Shrink.baseOpen

/-- A dominant map supplied just on a nonempty open of the quotient gives
a map on a genuine finite patch with the full orbit comparison. -/
theorem shrink_to_map (P : FinitePatch J) (j : A ⟶ P.O) [IsOpenImmersion j.hom]
    (p : A ⟶ Y) [IsDominant p.hom] [Nonempty Y.X] :
    ∃ (H : P.Shrink) (q : H.patch.O ⟶ Y), IsDominant q.hom := by
  obtain ⟨x⟩ := p.hom.denseRange.nonempty
  obtain ⟨U,ha,hx,hU⟩ := exists_isAffineOpen_mem_and_subset
    (show j.hom x ∈ j.hom.opensRange from Set.mem_range_self x)
  let H := P.restrict U ha ⟨_,hx⟩
  have sub : Set.range H.j.hom ⊆ Set.range j.hom := (P.restrict_range U ha ⟨_,hx⟩).le.trans hU
  let a : H.patch.O ⟶ A := ⟨IsOpenImmersion.lift j.hom H.j.hom sub, by
    rw [← j.over,← Category.assoc,IsOpenImmersion.lift_fac,H.j.over]⟩
  have eq : a.hom ≫ j.hom = H.j.hom := IsOpenImmersion.lift_fac ..
  have : IsDominant a.hom := by
    constructor
    intro z
    rw [j.hom.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
      ← Set.range_comp]
    change j.hom z ∈ closure (Set.range (a.hom ≫ j.hom))
    rw [eq]
    exact H.baseDense _
  exact ⟨H,a ≫ p,inferInstanceAs (IsDominant (a.hom ≫ p.hom))⟩
end Descent

section Local
variable {S S₀ : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
  {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}

/-- A smooth local chart of the original atlas, with a map to a curve
carrying one nonzero regular differential. Only arrows whose two endpoints lift to this chart are tested. -/
structure LocalFormProjection (J₀ : ComplexAtlas R₀) where
  U : SchFT ℂ
  j : U ⟶ J₀.obj
  [chart : Smooth j.hom]
  Y : SchFT ℂ
  [integral : AlgebraicGeometry.IsIntegral Y.X]
  [sm : Smooth Y.π]
  [pr : IsProjective Y.π]
  dim : topologicalKrullDim Y.X = 1
  form : OAI.NumberTheory.Vojta.Geometry.Eff (canonical Y.π)
  g : U ⟶ Y
  inv : ∀ (u v : U.ratPt) (r : J₀.arr.ratPt), J₀.source r = j.pt u →
    J₀.target r = j.pt v → g.pt u = g.pt v

attribute [local instance] LocalFormProjection.chart LocalFormProjection.integral
  LocalFormProjection.sm LocalFormProjection.pr FinitePatch.et FinitePatch.onto FinitePatch.fin
  FinitePatch.smT FinitePatch.inc FinitePatch.irr FinitePatch.qp FinitePatch.sm

/-- The domain, target and projection may all depend on the nonclosed
point. No compatibility between different charts is requested. -/
def LocalFormSeparates (J₀ : ComplexAtlas R₀) : Prop :=
  ∀ ⦃x y : J₀.obj.X⦄, x < y → ∃ (F : LocalFormProjection J₀) (u : F.U.X),
    F.j.hom u = y ∧ ∃ t : F.Y.X, t < F.g.hom u

/-- Pull back a single chart along the normalized part and descend only
over the open image of that pullback in the coarse patch. -/
theorem LocalFormProjection.on_patch (F : LocalFormProjection J₀)
    (f : J.obj ⟶ J₀.obj) (k : R.R ⟶ R₀.R) (ks : k ≫ R₀.s = R.s ≫ f.hom)
    (kt : k ≫ R₀.t = R.t ≫ f.hom) (P : FinitePatch J) (y : P.T.X)
    (u : F.U.X) (hu : F.j.hom u = (P.v ≫ f).hom y) (t : F.Y.X) (ht : t < F.g.hom u) :
    ∃ (H : P.Shrink) (q : H.patch.O ⟶ F.Y), IsDominant q.hom := by
  let r : J.arr ⟶ J₀.arr := ⟨k,by
    change k ≫ R₀.s ≫ J₀.base = R.s ≫ J.base
    rw [← Category.assoc,ks,Category.assoc,f.over]⟩
  have hs : r ≫ J₀.src = J.src ≫ f := SFT.Hom.ext ks
  have hd : r ≫ J₀.tgt = J.tgt ≫ f := SFT.Hom.ext kt
  let m := P.v ≫ f
  let a := pullback.fst m F.j
  let b := pullback.snd m F.j
  have sq : IsPullback a.hom b.hom m.hom F.j.hom := SFT.pullback_hom m F.j
  have : Smooth a.hom := MorphismProperty.of_isPullback (P := @Smooth) sq.flip F.chart
  have : Smooth (pullback m F.j).π := by rw [← a.over]; infer_instance
  have : Smooth (a ≫ P.g).hom := inferInstanceAs (Smooth (a.hom ≫ P.g.hom))
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := m.hom) (g := F.j.hom) y u hu.symm
  have : IsDominant (b ≫ F.g).hom := by
    apply dominant_at F.dim.le _ (sq.isoPullback.inv z) (t := t)
    rw [SFT.comp_hom,Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply sq.isoPullback.inv b.hom,sq.isoPullback_inv_snd,hz]
    exact ht
  have comm (x : (pullback m F.j).ratPt) :
      f.pt (P.v.pt (a.pt x)) = F.j.pt (b.pt x) := by
    rw [← SFT.pt_comp P.v,← SFT.pt_comp a,show a ≫ m = b ≫ F.j from pullback.condition,SFT.pt_comp]
  have same (x x' : (pullback m F.j).ratPt) (e : (a ≫ P.g).pt x = (a ≫ P.g).pt x') :
      (b ≫ F.g).pt x = (b ≫ F.g).pt x' := by
    obtain ⟨w,hw,hw'⟩ := P.orbit.orbit (a.pt x) (a.pt x') e
    rw [SFT.pt_comp,SFT.pt_comp]
    apply F.inv _ _ (r.pt w)
    · change J₀.src.pt (r.pt w) = _
      rw [← SFT.pt_comp,hs,SFT.pt_comp]
      exact (congrArg f.pt hw).trans (comm x)
    · change J₀.tgt.pt (r.pt w) = _
      rw [← SFT.pt_comp,hd,SFT.pt_comp]
      exact (congrArg f.pt hw').trans (comm x')
  obtain ⟨V,j,g,hj,_,hg,_⟩ := descend_on_image (a ≫ P.g) (b ≫ F.g) same
  exact shrink_to_map P j g

/-- Return an actual Cartesian refinement and compactification, not a
rational map on the coarse space supplied as a new hypothesis. -/
theorem local_completion (H : LocalFormSeparates J₀) (f : J.obj ⟶ J₀.obj)
    [LocallyQuasiFinite f.hom] (k : R.R ⟶ R₀.R) (ks : k ≫ R₀.s = R.s ≫ f.hom)
    (kt : k ≫ R₀.t = R.t ≫ f.hom) (P : FinitePatch J) :
    ∃ (D : P.Shrink) (W : WindowCompletion D.patch.O) (F : LocalFormProjection J₀)
      (p : W.T ⟶ F.Y), IsDominant p.hom := by
  obtain ⟨a,b,hab⟩ := (positive_pair _).mp P.pos
  obtain ⟨x,rfl⟩ := P.g.hom.surjective a
  obtain ⟨y,hxy,rfl⟩ := Flat.generalizingMap P.g.hom (Scheme.le_iff_specializes.mp hab.le)
  have h : x < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
    (fun e ↦ hab.not_ge (P.g.hom.continuous.specialization_monotone e))
  obtain ⟨F,u,hu,t,ht⟩ := H (f.hom.strictMono_of_locallyQuasiFinite
    (P.v.hom.strictMono_of_locallyQuasiFinite h))
  obtain ⟨D,q,hq⟩ := F.on_patch f k ks kt P y u hu t ht
  obtain ⟨Z,w,p,eq,hi,hz,hir,sm,pr,_,snc⟩ := relative_pair q
  have : IsDominant (w.hom ≫ p.hom) := by rw [← SFT.comp_hom,eq]; exact hq
  exact ⟨D,⟨Z,w,hz,snc⟩,F,p,IsDominant.of_comp w.hom p.hom⟩
end Local

section Dimension
variable {S₀ : Scheme.{0}} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
attribute [local instance] GroupProjection.integral GroupProjection.sm GroupProjection.pr
  LocalFormProjection.chart

/-- The old global separation test is a special case with identity charts. -/
theorem local_of_global (h : GroupSeparates J₀) : LocalFormSeparates J₀ := by
  intro x y hxy
  obtain ⟨F,t,ht⟩ := h hxy
  let A : LocalFormProjection J₀ := {
    U := J₀.obj
    j := 𝟙 _
    chart := inferInstanceAs (Smooth (𝟙 J₀.obj.X))
    Y := F.Y
    dim := F.dim
    form := (canonical_trivial_of_addition F.dim F.add).eff_iff.mpr eff_one
    g := F.g
    inv := by
      intro u v r hu hv
      change J₀.source r = u at hu
      change J₀.target r = v at hv
      rw [← hu,← hv]
      exact F.inv r }
  exact ⟨A,y,rfl,t,ht⟩

/-- No coverage condition on closed points and no finite list of charts. -/
def LocalFormCharts (J₀ : ComplexAtlas R₀) : Prop :=
  ∀ ⦃x y : J₀.obj.X⦄, x < y → ∃ (F : LocalFormProjection J₀),
    LocallyQuasiFinite F.g.hom ∧ y ∈ Set.range F.j.hom

/-- A point over a nonclosed complex point is nonclosed even if the chart
misses the chosen specialization. This is where finite type is used. -/
theorem specialization_up {A B : SchFT ℂ} (j : A ⟶ B) {u : A.X} {x : B.X}
    (h : x < j.hom u) : ∃ v : A.X, v < u := by
  by_contra hn
  have hu : IsClosed ({u} : Set A.X) := by
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm ?_ subset_closure
    intro v hv
    have hl : v ≤ u := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hv)
    have hr : u ≤ v := by_contra fun ng ↦ hn ⟨v, lt_of_le_not_ge hl ng⟩
    exact show v = u from ((Scheme.le_iff_specializes.mp hr).antisymm
      (Scheme.le_iff_specializes.mp hl)).eq
  have : JacobsonSpace B.X := LocallyOfFiniteType.jacobsonSpace B.π
  have hj : IsClosed ({j.hom u} : Set B.X) := j.hom.closePoints_subset_preimage_closedPoints
    (show u ∈ closedPoints A.X from hu)
  exact h.ne ((Scheme.le_iff_specializes.mp h.le).mem_closed hj rfl)

theorem LocalFormCharts.separates (h : LocalFormCharts J₀) : LocalFormSeparates J₀ := by
  intro x y hxy
  obtain ⟨F,hfin,u,rfl⟩ := h hxy
  obtain ⟨v,hv⟩ := specialization_up F.j hxy
  exact ⟨F,u,rfl,_,F.g.hom.strictMono_of_locallyQuasiFinite hv⟩

/-- A strict three-point chain would lift at its middle point and give
one in the target curve, even when the bottom point is outside the chart. -/
theorem LocalFormCharts.dim_le (h : LocalFormCharts J₀) :
    topologicalKrullDim J₀.obj.X ≤ 1 := by
  apply (curve_order _).mpr
  intro y
  by_cases low : IsMin y
  · exact Or.inl low
  right
  obtain ⟨x,hx⟩ : ∃ x, x < y := by
    by_contra hn
    exact low (fun x e ↦ by_contra fun ne ↦ hn ⟨x,lt_of_le_not_ge e ne⟩)
  obtain ⟨F,hfin,u,rfl⟩ := h hx
  obtain ⟨v,hv⟩ := specialization_up F.j hx
  have strict := F.g.hom.strictMono_of_locallyQuasiFinite
  have high := ((curve_order _).mp F.dim.le (F.g.hom u)).resolve_left
    (fun m ↦ (strict hv).not_ge (m (strict hv).le))
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Flat.generalizingMap F.j.hom (Scheme.le_iff_specializes.mp hz)
  have le := Scheme.le_iff_specializes.mpr hw
  apply F.j.hom.continuous.specialization_monotone
  by_contra ne
  have lt := strict (lt_of_le_not_ge le ne)
  exact lt.not_ge (high lt.le)
end Dimension

open LogPullback CurvePeriod
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut

section Arithmetic
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction finiteReal WindowCompletion.sm WindowCompletion.proj
  WindowCompletion.inc WindowCompletion.integral SheetModel.integral SheetModel.proj SheetModel.smooth
  FinitePatch.irr FinitePatch.sm RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
  RealLocalLift.modV RealLocalLift.finV RealLocalLift.count FinitePatch.Shrink.baseOpen
  LocalFormProjection.integral LocalFormProjection.sm LocalFormProjection.pr Positive.Active.Part.cl
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-! ## What a failed curve would imply, with no extra period hypothesis -/
section Failure
variable {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
  {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ}

/-- Purely algebraic consequences on the actual projective curve and the
uncovered window. This is a necessary obstruction, not assumed as a test. -/
structure Vanishing (P : PlaceSheet ρ L z α l) : Prop where
  dim : topologicalKrullDim P.X.T.B.Z.X = 1
  not_line : ¬ Nonempty (P.X.T.B.Z ≅ projectiveLine)
  zero : hd P.X.T.B.Z.π (canonical P.X.T.B.Z.π) = 0
  base_zero : hd P.X.W.T.π (canonical P.X.W.T.π) = 0
  no_image : ¬ OpenFormImage P.X.T.B.Z
  no_base : ¬ OpenFormImage P.Q.O
  log_bound : degree (canonical P.X.T.B.Z.π) + (P.X.T.B.boundary.divisor.ncard : ℤ) ≤ 0

omit [NumberField K] in
/-- Neither a group law nor a parametrization is part of this dichotomy. -/
theorem vanishing_of_failure (P : PlaceSheet ρ L z α l) (d : topologicalKrullDim P.Q.O.X = 1)
    (bad : ¬ QuotientTarget P.X.r) : Vanishing b P := by
  have hc := PureFrameTate.selected_compatible L.charts (P.N.frameOn P.ec P.C P.Q P.hQ L.cover)
  have dz := (P.X.curve_geometry d).1
  have dw := (Resolved.etale_dim P.X.W.j).symm.trans d
  have ne : ¬ OAI.NumberTheory.Vojta.Geometry.Eff (canonical P.X.T.B.Z.π) :=
    fun h ↦ bad (target_of_low_shapes P.X hc d (Differential.lowShapes_of_effective dz h))
  have nb : ¬ OAI.NumberTheory.Vojta.Geometry.Eff (canonical P.X.W.T.π) :=
    fun h ↦ ne (Differential.pull_effective P.X.T.B.μ P.X.T.B.point dz dw h)
  exact ⟨dz,fun ⟨e⟩ ↦ bad (target_of_rational_sheet P.X hc d e),
    le_antisymm (le_of_not_gt (mt (eff_iff_hd _).mpr ne)) (hd_nonneg _ _),
    le_antisymm (le_of_not_gt (mt (eff_iff_hd _).mpr nb)) (hd_nonneg _ _),
    fun h ↦ ne (h.effective dz),fun h ↦ nb ((h.along_open P.X.W.j).effective dw),
    log_bound_of_no_target P.X d bad⟩

omit [NumberField K] in
/-- A positive-genus image on any open of the *uncovered* window suffices,
even if its canonical degree is zero and the map is not given on the boundary. -/
theorem target_of_open_form (P : PlaceSheet ρ L z α l) (d : topologicalKrullDim P.Q.O.X = 1)
    (h : OpenFormImage P.Q.O ∨ OpenFormImage P.X.T.B.Z) : QuotientTarget P.X.r := by
  by_contra bad
  have v := vanishing_of_failure b P d bad
  exact h.elim v.no_base v.no_image
end Failure

omit [NumberField K] in
/-- Failure of the connected route in dimension at most one forces a
*single* K-curve on which every actual lift at every place gives the
algebraic obstruction, at every depth including zero. -/
theorem connected_failure (dim : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 1)
    (hn : ¬ ConnectedTargets.{i} T b) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z)
      (C : AtlasAction D α z), C.SaturatedConnected ∧ topologicalKrullDim Z = 1 ∧
      ∀ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
        ∀ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ),
          Nonempty (PlaceSheet σ L z α l) ∧ ∀ P : PlaceSheet σ L z α l, Vanishing b P := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  unfold ConnectedTargets at hn
  simp only [not_forall] at hn
  obtain ⟨Z,z,α,e,hc,hr,hd,C,hC,fail⟩ := hn
  obtain ⟨haZ,hftZ,_⟩ := node_affine_finiteType e
  have hz := le_antisymm ((pullback.lift z α e).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans dim)
    ((WithBot.one_le_iff_pos _).mpr hd)
  have hs : NodeSaturated D α z := (nodeSaturated_iff D α z).mpr ⟨C.act,C.over,C.source⟩
  refine ⟨Z,z,α,e,hc,hr,C,hC,hz,?_⟩
  intro σ
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  intro L l
  have sq := IsPullback.of_hasPullback z (Sp.map σ)
  refine ⟨⟨(exists_place_sheet (D := D) (b := b) (z := z) (α := α) σ L e hd hs sq l).choose⟩,?_⟩
  intro P
  exact vanishing_of_failure b P (P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz))
    (fun ok ↦ fail ⟨σ,L,l,P,ok⟩)

omit [NumberField K] in
/-- With one real local lift the obstruction is nonvacuous: failure would
produce a smooth projective integral complex curve of geometric genus zero
not isomorphic to the projective line. No genus classification is invoked. -/
theorem connected_or_genus_zero (dim : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 1)
    (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) :
    ConnectedTargets.{i} T b ∨
    ∃ (Y : SchFT ℂ) (_ : AlgebraicGeometry.IsIntegral Y.X) (_ : Smooth Y.π) (_ : IsProjective Y.π),
      topologicalKrullDim Y.X = 1 ∧ hd Y.π (canonical Y.π) = 0 ∧
      degree (canonical Y.π) ≤ 0 ∧ ¬ Nonempty (Y ≅ projectiveLine) := by
  refine or_iff_not_imp_left.mpr fun hn ↦ ?_
  obtain ⟨Z,z,α,e,hc,hr,C,hC,hz,fail⟩ := connected_failure T b dim hn
  obtain ⟨⟨P⟩,all⟩ := fail ρ L 0
  have v := all P
  exact ⟨_,P.X.T.B.integral,P.X.T.B.smooth,P.X.T.B.proj,v.dim,v.zero,
    (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans v.log_bound,v.not_line⟩

omit [NumberField K] in
/-- Reselect the sheet over the smaller window, keeping the actual place,
lift, depth, normalized part and open-locus constraint. -/
theorem rechoose_local_sheet {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
    {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ}
    (P : PlaceSheet ρ L z α l) (hd : topologicalKrullDim P.Q.O.X = 1)
    (h : LocalFormSeparates (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) :
    ∃ P' : PlaceSheet ρ L z α l, LowShapes P'.X.T.B.Z ∧ QuotientTarget P'.X.r := by
  let R := RelativeDiagonal.scalarAtlas D (Sp.map ρ ≫ b)
  let f := P.N.partFibre P.ec P.C
  let q := P.N.O.ι.fromNormalization
  have hf : IsFinite f.hom := by
    have := P.N.finite
    change IsFinite (P.C.e.hom ≫ q ≫ pullback.lift P.y (P.v ≫ α) P.ec)
    infer_instance
  have hu : f.hom ≫ R.u = P.C.e.hom ≫ q ≫ P.v ≫ α := by
    change (P.C.e.hom ≫ q ≫ pullback.lift P.y (P.v ≫ α) P.ec) ≫ pullback.snd _ _ = _
    rw [Category.assoc,Category.assoc,pullback.lift_snd]
  obtain ⟨hs,ht⟩ := P.N.part_cartesian P.ec P.C
  obtain ⟨k,ks,kt,_⟩ := R.arrow_map P.C.complex f (P.C.map ≫ pullback.fst D.t (q ≫ P.v ≫ α))
    (by rw [hu]; exact ht.w) (by rw [hu]; exact hs.w.symm)
  obtain ⟨H,W,F,p,hp⟩ := local_completion h f k ks kt P.Q
  have hQ : Set.range H.patch.v.hom ⊆ P.C.e.hom ⁻¹'
      (P.N.O.ι.fromNormalization ⁻¹' (P.N.O : Set P.Y)) := by
    rw [H.v_eq]
    rintro _ ⟨x,rfl⟩
    exact P.hQ (Set.mem_range_self (H.u.hom x))
  have hd' : topologicalKrullDim H.patch.O.X = 1 := le_antisymm
    (H.j.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd.le)
    ((WithBot.one_le_iff_pos _).mpr H.patch.pos)
  obtain ⟨X,hX⟩ := section_model_over (P.N.frameOn P.ec P.C H.patch hQ L.cover) W l
  subst W
  have := dominant_of_etale_point X.T.B.point
  have : IsDominant (X.T.B.μ ≫ p).hom := inferInstanceAs (IsDominant (X.T.B.μ.hom ≫ p.hom))
  have dz := (X.curve_geometry hd').1
  have shape := Differential.lowShapes_of_effective dz
    (Differential.pull_effective (X.T.B.μ ≫ p) (curve_etale_point _ dz F.dim) dz F.dim F.form)
  exact ⟨{ P with Q := H.patch, hQ := hQ, X := X },shape,target_of_low_shapes X
    (PureFrameTate.selected_compatible L.charts (P.N.frameOn P.ec P.C H.patch hQ L.cover)) hd' shape⟩

include T in
omit [NumberField K] in
/-- Every saturated curve, not just an action-connected one. Both the
embedding and the level are fixed before the curve is chosen. -/
theorem local_target_at_level (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (h : LocalFormSeparates (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ)
    {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U} (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (hz : topologicalKrullDim Z = 1) (hs : NodeSaturated D α z) :
    ∃ P : PlaceSheet ρ L z α l, LowShapes P.X.T.B.Z ∧ QuotientTarget P.X.r := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  obtain ⟨haZ,hftZ,_⟩ := node_affine_finiteType e
  have hd : 0 < topologicalKrullDim Z := hz ▸ zero_lt_one
  obtain ⟨P,_⟩ := exists_place_sheet (D := D) (b := b) (z := z) (α := α) ρ L e hd hs
    (IsPullback.of_hasPullback z (Sp.map ρ)) l
  exact rechoose_local_sheet b P (P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz)) h

omit [NumberField K] in
theorem curve_shapes_of_local_projections (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (h : LocalFormSeparates (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : CurveShapes.{i} T b := by
  intro Z z α e hc hr hz C _
  obtain ⟨P,hP,_⟩ := local_target_at_level T b ρ L h 0 e hz
    ((nodeSaturated_iff D α z).mpr ⟨C.act,C.over,C.source⟩)
  exact ⟨ρ,L,0,P,hP⟩

omit [NumberField K] in
/-- The chart hypothesis on the complex atlas implies the dimension
bound, so there is no additional arithmetic dimension assumption. -/
theorem node_targets_of_local_charts (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (h : LocalFormCharts (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : NodeTargets.{i} T b := by
  intro Z z α e hc hr hd hsat
  have := fibreMap_closed e ρ
  have hz := (fibreMap e ρ).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans h.dim_le
  let sq := IsPullback.of_hasPullback z (Sp.map ρ)
  obtain ⟨_,hs,ht⟩ := field_fpqc ρ
  have := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hs
  have := MorphismProperty.of_isPullback (P := @Flat) sq.flip ht
  have dim := le_antisymm (curve_bound_down (pullback.fst z (Sp.map ρ)) hz)
    ((WithBot.one_le_iff_pos _).mpr hd)
  obtain ⟨P,_,hp⟩ := local_target_at_level T b ρ L h.separates 0 e dim hsat
  exact ⟨ρ,L,0,P,hp⟩

omit [NumberField K] in
theorem connected_targets_of_local_charts (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (h : LocalFormCharts (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : ConnectedTargets.{i} T b :=
  connected_targets_of_targets T b (node_targets_of_local_charts T b ρ L h)
end Arithmetic

/-- The local charts belong only to the promise, never to the input. -/
theorem local_chart_enumeration :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧
      EnumeratesWithLift.{u,v,i} g (fun {_} {J} _ => LocalFormCharts J) := by
  obtain ⟨g,hg,hc,he,_⟩ := node_sheet_enumeration.{u,v,i}
  refine ⟨g,hg,hc,he,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,L,hlocal⟩ := lift
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  exact he c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (condition_of_connected_targets T h.generic (connected_targets_of_local_charts T h.generic ρ L hlocal))

#print axioms Differential.entire_of_effective
#print axioms Differential.lowShapes_of_effective
#print axioms Differential.pull_effective
#print axioms Differential.pull_on_open
#print axioms OpenFormImage.effective
#print axioms descend_on_image
#print axioms shrink_to_map
#print axioms LocalFormProjection.on_patch
#print axioms local_completion
#print axioms local_of_global
#print axioms LocalFormCharts.separates
#print axioms LocalFormCharts.dim_le
#print axioms vanishing_of_failure
#print axioms target_of_open_form
#print axioms connected_failure
#print axioms connected_or_genus_zero
#print axioms rechoose_local_sheet
#print axioms local_target_at_level
#print axioms curve_shapes_of_local_projections
#print axioms node_targets_of_local_charts
#print axioms connected_targets_of_local_charts
#print axioms local_chart_enumeration
end Positive.Whole.ConnectedCurve
end
