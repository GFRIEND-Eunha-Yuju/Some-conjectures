import DengVBAlgebraize
import DengVolumeBridge
import DengRankClumping
import DengLimitRank
import DengSheetBig
import DengInteriorArrow
import DengWindowNormalize
import DengActiveMono
import WholeCurveWindow

/-! # Metric frames on the actual Griffiths extension

A lower marking allows more than an identification with the adapted extension.
The exact discrepancy is a section with zeros supported on the removed divisor.
On a sheet, pulling back a balanced base marking also controls the reciprocal
length, even in the presence of ramification. For a curve with unipotent
normal monodromy the construction works in degree one and every power,
without a metric estimate as input. A fixed representation, however,
cannot supply the top of all sufficiently large powers. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.AlgebraicBlocks
open MetricCocycle
variable {Y : SchFT ℂ} {D : Set Y.X} {L : HolLine (Off D)} {w : Off D → ℝ}
    {T B : HolLine Y.ratPt} {A : Y.X.Line}

/-- The bound is on the reciprocal length. Multiplication by a holomorphic
coefficient preserves the very same subunit exponent, even at its zeros. -/
private theorem lower_mul_coeff {V : Set Y.ratPt} {r t : Off D → ℝ} {c : Y.ratPt → ℂ}
    (h : TopIdentify.Lower D V r) (hc : ∀ z ∈ V, ContinuousAt c z)
    (he : ∀ p : Off D, (t p)⁻¹ = ‖c p.val‖ * (r p)⁻¹) : TopIdentify.Lower D V t := by
  intro y hy hd
  obtain ⟨a,α,C,hα,hC,hr⟩ := h y hy hd
  refine ⟨a,α,(‖c y‖ + 1) * C,hα,by positivity,?_⟩
  have hb := ((hc y hy).norm.tendsto.comp (punct_nhds D y)).eventually_lt_const
    (lt_add_one ‖c y‖)
  filter_upwards [hr,hb] with p hp hq
  rw [he,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hq.le (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)))

/-- Twist by a section invertible on the complement. No positivity, upper
estimate on the target, or algebraicity of either compact line is assumed. -/
theorem LowerFrames.mul_section (h : LowerFrames D L w T) {s : (HolSheaf Y.ratPt).Raw}
    (hs : B.Reg s) (hne : ∀ p : Off D, vals s p.val ≠ 0) : LowerFrames D L w (T * B) := by
  let b := LineBundle.unitize s
  have hb (p : Off D) : B.RegAt p.val b := (hs _).unitize (vals_isUnit.mp (hne p))
  have eb (p : Off D) : vals b.val p.val = vals s p.val :=
    congrArg (fun a ↦ HolRing.value a) (LineBundle.unitize_apply (vals_isUnit.mp (hne p)))
  let ι := HolSheaf.map (offIncl D) (fun _ ↦ regAt_subtype_val)
  obtain ⟨f,hf⟩ := h
  refine ⟨fun p ↦ f p / vals s p.val,fun y ↦ ?_⟩
  obtain ⟨V,a,u,ho,hy,ha,hu,hl⟩ := hf y
  obtain ⟨d,hd⟩ := B.exists_frame y
  obtain ⟨W,hw,hw',hy'⟩ := mem_nhds_iff.mp hd.eventually
  let t := u * (restrictUnit D d * (restrictUnit D b)⁻¹)
  have et (p : Off D) : vals t.val p = vals u.val p * (vals d.val p.val / vals s p.val) := by
    simp only [t,Units.val_mul,map_mul,Pi.mul_apply,vals_inv,Pi.inv_apply,vals_restrict,eb,
      div_eq_mul_inv]
  refine ⟨V ∩ W,a * d,t,ho.inter hw',⟨hy,hy'⟩,fun z hz ↦ (ha z hz.1).mul (hw hz.2),?_,?_⟩
  · intro p hp
    refine ⟨?_,?_⟩
    · have h₁ : (ι.lineMap B).RegAt p (restrictUnit D d) :=
        ι.regAt_lineMap (x := p) (hw hp.2)
      have h₂ : (ι.lineMap B).RegAt p (restrictUnit D b) := ι.regAt_lineMap (x := p) (hb p)
      have ht := (hu p hp.1).1.mul (h₁.mul h₂.inv)
      rw [mul_inv_cancel,mul_one] at ht
      exact ht
    · simp only [et,(hu p hp.1).2,Units.val_mul,map_mul,Pi.mul_apply,div_eq_mul_inv]
      ac_rfl
  · refine lower_mul_coeff (r := length w u) (c := vals s / vals d.val)
      (fun z hz ↦ hl z hz.1) (fun z hz ↦ (holAt_ratio (hs z) (hw hz.2)).continuousAt) ?_
    intro p
    simp only [length,et,Pi.div_apply,norm_mul,norm_div,mul_inv,inv_div]
    ac_rfl

/-- A comparison extending across the boundary suffices. It need not be an isomorphism. -/
theorem LowerFrames.of_section (hD : SNC Y.π D) (hA : Prolongs D L w A)
    {s : (HolSheaf Y.ratPt).Raw} (hs : (T / Y.holLine cxPt A).Reg s)
    (hne : ∀ p : Off D, vals s p.val ≠ 0) : LowerFrames D L w T := by
  obtain ⟨f,hf⟩ := hA
  have h : LowerFrames D L w (Y.holLine cxPt A) := by
    refine ⟨f,fun y ↦ ?_⟩
    obtain ⟨V,a,u,ho,hy,ha,hu,hl⟩ := hf y
    exact ⟨V,a,u,ho,hy,ha,hu,TopIdentify.lower_of_adapted hD hl⟩
  simpa only [mul_div_cancel] using h.mul_section hs hne

/-- Exact test on an arbitrary analytic top, including a top obtained by
incidence. An arbitrary nonzero global section would not suffice. -/
theorem lowerFrames_iff_section [Smooth Y.π] [IsProjective Y.π]
    (hD : SNC Y.π D) (hw : ∀ p, 0 < w p) (hA : Prolongs D L w A) :
    LowerFrames D L w T ↔ ∃ s, (T / Y.holLine cxPt A).Reg s ∧
      ∀ p : Off D, vals s p.val ≠ 0 := by
  refine ⟨fun h ↦ ?_,fun ⟨_,hs,he⟩ ↦ LowerFrames.of_section hD hA hs he⟩
  obtain ⟨N,e⟩ := AnalyticLine.algebraize Y T
  have hn : LowerLine D L w N := h.change e.symm
  obtain ⟨g,hg⟩ := hn
  obtain ⟨f,hf⟩ := hA
  obtain ⟨s,⟨hs,he⟩,_⟩ := TopIdentify.compare_lower hD hw hf.upper hg
  obtain ⟨u,hu⟩ := e
  have ht := LineBundle.principal_mul_eq_iff.mp hu
  rw [map_div] at hs
  refine ⟨u.val * s,?_,fun p ↦ ?_⟩
  · simpa only [div_mul_div_cancel] using ht.mul hs
  · rw [map_mul,Pi.mul_apply,he]
    exact mul_ne_zero (vals_ne u _) (div_ne_zero (hf.ne p) (hg.ne p))

/-- Real boundary modifications, with no comparison morphism supplied. -/
theorem lowerFrames_boundary_pow (hD : SNC Y.π D) (hA : Prolongs D L w A) (m : ℕ) :
    LowerFrames D L w (Y.holLine cxPt (A * boundaryLine D ^ m)) := by
  let s := (Y.π.anHolMap cxPt).rawMap (boundarySection D)
  have hs : (Y.holLine cxPt (boundaryLine D)).Reg s :=
    (Y.π.anHolMap cxPt).reg_lineMap (cuts_boundary hD.isCartier).reg
  refine LowerFrames.of_section hD hA (s := s ^ m) ?_ (fun p ↦ ?_)
  · rw [map_mul,map_pow,mul_div_cancel_left]
    exact hs.pow m
  · rw [map_pow,Pi.pow_apply]
    apply pow_ne_zero
    rw [show s = (Y.π.anHolMap cxPt).rawMap (boundarySection D) from rfl,vals_hol,
      p.val.val.eval_ne_zero_iff,
      isUnit_boundarySection hD.isClosed hD.isCartier]
    exact p.property

end Positive.Active.Deng.AlgebraicBlocks

namespace Positive.Active.Deng.AlgebraicBlocks
open MetricCocycle
variable {Y : SchFT ℂ} [IsIntegral Y.X] [IsProjective Y.π]
  {D : Set Y.X} {L : HolLine (Off D)} {w : Off D → ℝ} {A : Y.X.Line}

/-- Multiplying the finite dimensional space of regular functions by a
nonzero member is injective, so the constant function one has a preimage. -/
private theorem unit_of_regular {s : Y.X.Raw} (hs : (1 : Y.X.Line).Reg s)
    (hne : Y.X.atGen s ≠ 0) (x : Y.X) : IsUnit (s x) := by
  let := Y.π.spFn.toAlgebra
  let := IsProjective.isProper Y.π
  let U := Volume.sections Y.π (1 : Y.X.Line)
  have : Module.Finite ℂ U := Volume.finite_sections Y.π _
  let F : U →ₗ[ℂ] U :=
    { toFun := fun a ↦ ⟨Y.X.atGen s * a.val,by
        obtain ⟨t,ht,he⟩ := a.property
        exact ⟨s * t,by simpa only [one_mul] using hs.mul ht,by rw [map_mul,he]⟩⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add _ a.val b.val)
      map_smul' := fun c a ↦ Subtype.ext (mul_smul_comm c _ a.val) }
  have hi : Function.Injective F := fun a b e ↦ Subtype.ext
    (mul_left_cancel₀ hne (congrArg Subtype.val e))
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hi
    (⟨1,1,LineBundle.reg_one _,map_one _⟩ : U)
  obtain ⟨t,ht,he⟩ := a.property
  have hst : (1 : Y.X.Line).Reg (s*t) := by simpa only [one_mul] using hs.mul ht
  have e : s * t = 1 := hst.eq_of_atGen_eq (LineBundle.reg_one _) (by
    rw [map_mul,he,map_one]; exact congrArg Subtype.val ha)
  apply isUnit_of_mul_isUnit_left (y := t x)
  change IsUnit ((s * t) x)
  rw [e]; exact isUnit_one

/-- The inverse boundary twist has the right isomorphism on the entire
open, but *no* possible lower marking, even after changing that isomorphism. -/
theorem inverse_boundary_obstruction [Smooth Y.π] (hD : SNC Y.π D) (hd : D.Nonempty)
    (hw : ∀ p, 0 < w p) (hA : Prolongs D L w A) :
    (restrictLine D (Y.holLine cxPt (A / boundaryLine D))).Isomorphic L ∧
    ¬ LowerFrames D L w (Y.holLine cxPt (A / boundaryLine D)) := by
  have hb := (cuts_boundary hD.isCartier).reg
  have hu {x : Y.X} : IsUnit (boundarySection D x) ↔ x ∉ D :=
    isUnit_boundarySection hD.isClosed hD.isCartier
  constructor
  · let s := (Y.π.anHolMap cxPt).rawMap (boundarySection D)
    let b := LineBundle.unitize s
    let ι := HolSheaf.map (offIncl D) (fun _ ↦ regAt_subtype_val)
    refine LineBundle.Isomorphic.trans ?_ hA.iso
    refine ⟨restrictUnit D b,LineBundle.principal_mul_eq_iff.mpr ?_⟩
    change (ι.lineMap (Y.holLine cxPt A) / ι.lineMap (Y.holLine cxPt (A / boundaryLine D))).Reg _
    rw [← map_div,← map_div,div_div_eq_mul_div,mul_div_cancel_left]
    intro p
    have hs : IsUnit (s p.val) := vals_isUnit.mp (by
      rw [show s = (Y.π.anHolMap cxPt).rawMap (boundarySection D) from rfl,vals_hol,p.val.val.eval_ne_zero_iff,hu]
      exact p.property)
    exact ι.regAt_lineMap (x := p) (((Y.π.anHolMap cxPt).reg_lineMap hb p.val).unitize hs)
  · intro h
    obtain ⟨s,hs,he⟩ := (lowerFrames_iff_section hD hw hA).mp h
    rw [map_div,div_div_cancel_left,← map_inv] at hs
    obtain ⟨p⟩ := MetricCocycle.exists_off hD
    obtain ⟨t,ht,ht'⟩ := eff_iff_atGen.mp (ProlongSection.eff _ hs (he p))
    have hb' := (hb p.val.val.support).atGen_ne_zero (hu.mpr p.property)
    have hr := hb.mul ht
    rw [mul_inv_cancel] at hr
    obtain ⟨x,hx⟩ := hd
    have hunit := unit_of_regular (Y := Y) hr (by rw [map_mul]; exact mul_ne_zero hb' ht') x
    exact (hu.mp (isUnit_of_mul_isUnit_left (y := t x) hunit)) hx

end Positive.Active.Deng.AlgebraicBlocks

namespace Positive.Active.Deng.MetricCocycle
variable {Y Z : SchFT ℂ} {D : Set Y.X} {A : Y.X.Line} {L : HolLine (Off D)}
  {w : Off D → ℝ} {f : Off D → ℂ}

/-- Both bounds are subpower *before* pulling back. In particular the
exponent `1/2` is spent upstairs, not multiplied by a ramification index. -/
theorem Presents.pull_balanced (hD : SNC Y.π D) (μ : Z ⟶ Y)
    {K : HolLine (Off (μ.hom ⁻¹' D))}
    (h : Presents D L A f (fun V u ↦ Upper D V (length w u) ∧
      Upper D V (fun p ↦ (length w u p)⁻¹)))
    (j : FramePull (restrictMap μ D) L K 1) :
    Prolongs (μ.hom ⁻¹' D) K (w ∘ restrictMap μ D) (μ.hom.lineMap A) := by
  refine ⟨f ∘ restrictMap μ D,fun z ↦ ?_⟩
  obtain ⟨U,a,u,ho,hz,ha,hu,hl,hr⟩ := h (μ.pt z)
  obtain ⟨b,ht⟩ := algebraic_frame_pull μ A a
  obtain ⟨t,hs⟩ := j u
  refine ⟨μ.pt ⁻¹' U,b,t,ho.preimage (μ.continuous_pt _),hz,
    fun x hx ↦ (ht x).1 (ha _ hx),fun p hp ↦ ⟨(hs p).1 (hu (restrictMap μ D p) hp).1,?_⟩,?_⟩
  · rw [(hs p).2,(hu (restrictMap μ D p) hp).2,(ht p.val).2,Pi.one_apply,one_mul,Pi.one_apply,one_mul]
    rfl
  · intro x hx hd c
    obtain ⟨a'⟩ := equation_exists hD.isCartier (μ.pt x)
    have he : length (w ∘ restrictMap μ D) t = length w u ∘ restrictMap μ D := by
      funext p; simp only [length,Function.comp_apply,(hs p).2,Pi.one_apply,one_mul]
    rw [he]
    obtain ⟨C,hC,hb⟩ := (hr _ hx hd a').off_pullback hD.isClosed a' c (1/2) (by norm_num)
    exact ⟨(hl _ hx hd a').off_pullback hD.isClosed a' c,1/2,C,by norm_num,hC,hb⟩

/-- Invert a frame transport over a local holomorphic section of the map.
Only the ratios of regular frames, not the individual gauges, are holomorphic. -/
theorem FramePull.lift_local {X Y : Type} [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] {K : HolLine X} {L : HolLine Y}
    {a : X → Y} {g : X → ℂ} (j : FramePull a L K g)
    {V : Set Y} (ho : IsOpen V) (r : Y → X)
    (hr : ∀ p ∈ V, HolAt r p) (he : ∀ p ∈ V, a (r p) = p)
    (t : (HolSheaf X).Rawˣ) (ht : ∀ p ∈ V, K.RegAt (r p) t) :
    ∃ u : (HolSheaf Y).Rawˣ, ∀ p ∈ V, L.RegAt p u ∧ g (r p) * vals u.val p = vals t.val (r p) := by
  have ng (p : X) : g p ≠ 0 := by
    obtain ⟨v,hv⟩ := j 1
    exact left_ne_zero_of_mul (by rw [← (hv p).2]; exact vals_ne v p)
  let f (p : Y) := vals t.val (r p) / g (r p)
  have h (p : Y) : ∃ s, p ∈ V → L.RegAt p s ∧ vals s =ᶠ[𝓝 p] f := by
    obtain ⟨d,hd⟩ := L.exists_frame p
    obtain ⟨b,hb⟩ := j d
    let c := (vals t.val / vals b.val) ∘ r
    refine ⟨HolSheaf.germ c * d.val,fun hp ↦ ?_⟩
    have hc : HolAt c p := (holAt_ratio (ht p hp) ((hb _).1 (by rwa [he p hp]))).comp (hr p hp)
    refine ⟨hd.left_mul (HolSheaf.regAt_germ hc),?_⟩
    filter_upwards [ho.eventually_mem hp,hc.eventually] with q hq hq'
    rw [map_mul,Pi.mul_apply,show vals _ q = _ from value_holGerm hq']
    simp only [c,Function.comp_apply,Pi.div_apply,(hb (r q)).2,he q hq,f]
    rw [← div_div,div_mul_cancel₀ _ (vals_ne d q)]
  choose s hs using h
  let v : (HolSheaf Y).Raw := fun p ↦ s p p
  have hv (p : Y) (hp : p ∈ V) : vals v p = f p := (hs p hp).2.self_of_nhds
  have ev (p : Y) (hp : p ∈ V) : (LineBundle.unitize v).val p = s p p :=
    LineBundle.unitize_apply (vals_isUnit.mp (by rw [hv p hp]; exact div_ne_zero (vals_ne _ _) (ng _)))
  refine ⟨LineBundle.unitize v,fun p hp ↦ ⟨((hs p hp).1).congr ?_,?_⟩⟩
  · filter_upwards [ho.eventually_mem hp,(hs p hp).1.eventually,
      eventually_eventually_nhds.mpr (hs p hp).2] with q hq h₁ h₂
    exact (unique_vals h₁ (hs q hq).1 (EventuallyEq.trans h₂ (hs q hq).2.symm)).trans (ev q hq).symm
  · have eq : vals (LineBundle.unitize v).val p = f p :=
      (congrArg (fun z ↦ HolRing.value z) (ev p hp)).trans (hv p hp)
    rw [eq]; exact mul_div_cancel₀ _ (ng _)

/-- Discard components disjoint from the selected boundary. The equations
agree in the scheme stalks and the two lengths agree on a common open. -/
theorem Prolongs.frames_of_closed_diff [IsIntegral Y.X] {E : Set Y.X} {T : HolLine (Off E)}
    {g : Off E → ℂ} {v : Off E → ℝ} (hE : SNC Y.π E) (i : D ⊆ E) (hc : IsClosed (E \ D))
    (j : FramePull (forgetOff i) L T g) (e : ∀ p, w (forgetOff i p) = ‖g p‖ * v p)
    (ht : Prolongs E T v A) : HasFrames D L w := by
  classical
  obtain ⟨p₀⟩ := exists_off hE
  let U := {z : Y.ratPt | z.val.support ∉ E \ D}
  have ho : IsOpen U := hc.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
  let r (p : Off D) : Off E := if hp : p.val.val.support ∉ E then ⟨p.val,hp⟩ else p₀
  have er (p : Off D) (hp : p.val ∈ U) : (r p).val = p.val := by
    have hn : p.val.val.support ∉ E := fun h ↦ hp ⟨h,p.property⟩
    simp [r,hn]
  have hr (p : Off D) (hp : p.val ∈ U) : HolAt r p := by
    apply regAt_subtype.mpr
    apply regAt_subtype_val.congr
    filter_upwards [(ho.preimage continuous_subtype_val).eventually_mem hp] with q hq
    exact (er q hq).symm
  intro y hy
  obtain ⟨_,hf⟩ := ht
  obtain ⟨V,_,t,hV,hy',_,ht',ha⟩ := hf y
  have hW : IsOpen (V ∩ U) := hV.inter ho
  obtain ⟨u,hu⟩ := j.lift_local (hW.preimage continuous_subtype_val) r (fun p hp ↦ hr p hp.2)
    (fun p hp ↦ Subtype.ext (er p hp.2)) t (fun p hp ↦ (ht' _ (by rw [er p hp.2]; exact hp.1)).1)
  have hl (p : Off D) (hp : p.val ∈ V ∩ U) : length w u p = length v t (r p) := by
    have eq := e (r p)
    rw [show forgetOff i (r p) = p from Subtype.ext (er p hp.2)] at eq
    rw [length,length,← (hu p hp).2,norm_mul,eq,mul_left_comm,mul_assoc]
  refine ⟨V ∩ U,u,hW,⟨hy',fun h ↦ h.2 hy⟩,fun p hp ↦ (hu p hp).1,?_⟩
  intro z hz hd a
  have hde : E =ᶠ[𝓝 z.val.support] D := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [hc.isOpen_compl.eventually_mem hz.2] with x hx
    exact ⟨fun he ↦ by_contradiction fun h ↦ hx ⟨he,h⟩,fun h ↦ i h⟩
  let b : Equation E z := ⟨a.a,a.regular,(BlockRead.boundaryIdeal_stalk_eq_of_eventuallyEq hde).trans a.gen⟩
  have hm := punct_mem D (hW.mem_nhds hz)
  have tr : Tendsto r (punct D z) (punct E z) := by
    refine tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨(punct_nhds D z).congr' ?_,
      .of_forall (fun p ↦ (r p).property)⟩)
    filter_upwards [hm] with p hp using (er p hp.2).symm
  obtain ⟨hs,α,B,hα,hB,hb⟩ := ha z hz.1 (i hd) b
  refine ⟨?_,α,B,hα,hB,?_⟩
  · intro δ hδ
    obtain ⟨C,hC,hc'⟩ := hs δ hδ
    refine ⟨C,hC,?_⟩
    filter_upwards [hm,tr.eventually hc'] with p hp hq
    rw [hl p hp,← er p hp.2]; exact hq
  · filter_upwards [hm,tr.eventually hb] with p hp hq
    rw [hl p hp,← er p hp.2]; exact hq

open OAI.NumberTheory.Vojta.Geometry.Numerical in
/-- Every subset of an SNC divisor on a projective integral curve is closed. -/
theorem closed_of_curve_boundary [IsIntegral Y.X] [IsProjective Y.π]
    {E : Set Y.X} (hE : SNC Y.π E) (hd : topologicalKrullDim Y.X ≤ 1)
    (i : D ⊆ E) : IsClosed D := by
  obtain ⟨p⟩ := exists_off hE
  have hc := cuts_boundary hE.isCartier
  have hn : boundarySection E ≠ 0 := fun e ↦ ((isUnit_boundarySection hE.isClosed hE.isCartier).mpr
    p.property).ne_zero (congrFun e p.val.val.support)
  have hz := finiteZeros Y.π hd hc.reg hn
  have hz' : D ⊆ Function.support (vanishing (boundarySection E)) := by
    intro x hx he
    exact (isUnit_boundarySection hE.isClosed hE.isCartier).mp ((vanishing_eq_zero x).mp he) (i hx)
  rw [← Set.biUnion_of_singleton D]
  exact (hz.finite.subset hz').isClosed_biUnion (fun x hx ↦ hz.closed x (hz' hx))

/-- Transport the compact representative without changing the open frames. -/
theorem Prolongs.change_line {B : Y.X.Line} (ha : Prolongs D L w A) (e : A.Isomorphic B) :
    Prolongs D L w B := by
  obtain ⟨g,hg⟩ := ha
  obtain ⟨b,hb⟩ := (Y.π.anHolMap cxPt).isomorphic_lineMap e
  refine ⟨fun p ↦ g p / vals b.val p.val,fun y ↦ ?_⟩
  obtain ⟨U,a,t,ho,hy,hx,hu,hl⟩ := hg y
  refine ⟨U,b * a,t,ho,hy,fun z hz ↦ ?_,fun p hp ↦ ⟨(hu p hp).1,?_⟩,hl⟩
  · change ((Y.π.anHolMap cxPt).lineMap B).RegAt z _
    rw [← hb,Units.val_mul]; exact LineBundle.regAt_principal_mul.mpr (hx z hz)
  · rw [(hu p hp).2,Units.val_mul,map_mul,Pi.mul_apply,← mul_assoc,div_mul_cancel₀ _ (vals_ne b _)]

end Positive.Active.Deng.MetricCocycle

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames

namespace Positive.Active.SelectedFrame.Restriction
open Deng Higgs.Plucker Higgs.Plucker.BaseGauge Higgs.Plucker.GeneralSNC
  Higgs.Plucker.Transverse PolyDisc GriffithsPatch PathGeneration.LocalSystem
  Q478.Twelve.CentralPolarization PureFrameTate
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top WindowCompletion.inc

private theorem axis_char_one {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] {n : ℕ} {T : Fin n → Module.End ℂ B}
    (hu : ∀ i, IsNilpotent (T i - 1)) (χ : Character T) (i : Fin n) : χ.val i = 1 := by
  obtain ⟨v,hv⟩ := (eigenvalue χ i).exists_hasEigenvector
  obtain ⟨d,hd⟩ := hu i
  have he : (T i - 1).HasEigenvector (χ.val i - 1) v := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hv.2⟩
    rw [LinearMap.sub_apply,Module.End.one_apply,hv.apply_eq_smul,sub_smul,one_smul]
  have hz := he.pow_apply d
  rw [hd,LinearMap.zero_apply] at hz
  by_contra hne
  exact (smul_ne_zero (pow_ne_zero d (sub_ne_zero.mpr hne)) hv.2) hz.symm

variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {r : F.Restriction} {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} {h : PureFrameGrading.Compatible b G F.A F.q}
    {d : ℕ} {a : Cn d ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}
    {n : ℕ} {A : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement
namespace BoxMarking
variable (m : r.BoxMarking h a φ A ρ s)

theorem fullGauge_eq_logPart_of_unipotent (hu : m.UnipotentAxes) (t : Cn n) :
    fullGauge m.commute m.character_unit A (logBranch A t) =
      logPart m.commute m.character_unit A t := by
  apply LinearEquiv.ext
  intro v
  simp only [fullGauge,logPart,LinearEquiv.trans_apply]
  apply congrArg (assemble m.commute)
  funext χ
  simp only [LinearEquiv.piCongrRight_apply,blockGauge_apply]
  simp [GeneralSNC.scalar,GeneralSNC.weight,axis_char_one (m.all_unipotent hu)]

/-- Retain the exponent zero in the chart, instead of discarding the order
when passing to `ChartBound`. No boundary rank or growth datum is supplied. -/
theorem unipotent_pivot_bounds (hφ : HolOn φ (sncBox A ρ)) (hu : m.UnipotentAxes) :
    ∃ (c : 𝓘 → Cn n → ℂ) (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∃ l : ℝ,
        (∀ I : 𝓘, φ t ∈ I.domain h → HolAt (c I) t ∧ c I t ≠ 0 ∧
          l = ‖c I t‖ * Real.sqrt (I.metric h (φ t))) ∧
        (∀ I K : 𝓘, ∀ (hi : φ t ∈ I.domain h) (hk : φ t ∈ K.domain h),
          c I t * I.factor K h hi hk rfl = c K t) ∧
        l ≤ C * logs A t ^ k ∧ l⁻¹ ≤ C * logs A t ^ k := by
  let g := fun t ↦ fullGauge m.commute m.character_unit A (logBranch A t)
  let q := fun t ↦ m.q (logBranch A t)
  have hr : m.LimitRank g := fun p _ ↦ (m.arbitrary_limit p).le
  have hg : Moderate A ρ g := by
    rw [show g = logPart m.commute m.character_unit A from funext (m.fullGauge_eq_logPart_of_unipotent hu)]
    exact moderate_logPart _ _ _ _
  obtain ⟨D,k,hD,hd⟩ := hodge_logs m.horiz m.hs m.hsρ hg
  obtain ⟨u,C,hC,hb⟩ := exists_scalar_growth (q := q) (g := fun t ↦ (g t).symm)
    (r := m.rankAtCenter) (K := fun t ↦ D * logs A t ^ k) (by
      filter_upwards [self_mem_nhdsWithin] with t ht p _
      exact m.rank_eq ht p) (by
      filter_upwards [hd] with t ht
      refine ⟨mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (one_le_logs A t)) _),fun v ↦ ?_⟩
      simpa only [LinearEquiv.apply_symm_apply] using ht ((g t).symm v)) hr
  let N := ∑ p ∈ (r.markedModel h a m.u).steps, m.rankAtCenter p
  refine ⟨m.pivot g u,C * D^N,k*N,mul_pos hC (pow_pos hD N),?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t ht hx
  have hp := ht (q t) (q t).mem_hood
  refine ⟨_,fun I hi ↦ m.pivot_spec g u I hφ m.analyticRead_fullGauge hx hi hp.1,
    fun I K hi hk ↦ m.pivot_change g u I K hx hi hk,?_⟩
  rw [pow_mul,mul_assoc,← mul_pow]
  exact hp.2
end BoxMarking

open MetricCocycle
open private balancedAt balanced_of_frames balancedAt_mul from DengVolumeBridge
variable (r h a) (W : WindowCompletion P.O)
local notation "Ω" => Off W.edge

/-- The only local test is nilpotence of `T - 1` on the actual normal axes
in one marking at each boundary point. -/
def UnipotentBaseBoxes : Prop := ∀ y : W.T.ratPt, y.val.support ∈ W.edge →
  ∃ (D : BaseBox W y) (s : ℝ) (m : r.BoxMarking h a D.φ D.axes D.ρ s), m.UnipotentAxes

private theorem zero_order_data (hu : r.UnipotentBaseBoxes h a W)
    (y : W.T.ratPt) (hy : y.val.support ∈ W.edge) :
    let C := baseCocycle h W
    ∃ (D : BaseBox W y) (c : 𝓘 → Ω → ℂ) (l : Ω → ℝ) (K : ℝ) (k : ℕ), 0 < K ∧
      ∀ᶠ p in punct W.edge y,
        (∀ i, p ∈ C.domain i → HolAt (c i) p ∧ c i p ≠ 0 ∧
          l p = ‖c i p‖ * Real.sqrt (baseMetric h W i p)) ∧
        (∀ i j, p ∈ C.domain i → p ∈ C.domain j → c i p * C.factor i j p = c j p) ∧
        l p ≤ K * logFrameSize 0 (fun _ ↦ k) (D.normalCoord p.val) ∧
        (l p)⁻¹ ≤ K * logFrameSize 0 (fun _ ↦ k) (D.normalCoord p.val) := by
  obtain ⟨D,s,m,hm⟩ := hu y hy
  obtain ⟨c,C,k,hC,hc⟩ := m.unipotent_pivot_bounds D.hol hm
  let T := baseCocycle h W
  let c' := fun (I : 𝓘) (p : Off W.edge) ↦ c I (D.coord p)
  let l' := fun p ↦ ‖c' (T.anchor p) p‖ * Real.sqrt (baseMetric h W (T.anchor p) p)
  refine ⟨D,c',l',C,k,hC,?_⟩
  filter_upwards [D.inverse.1.eventually hc,D.inverse.2] with p hp hv
  obtain ⟨l,hi,hk,hl,hl'⟩ := hp
  have hs (I : 𝓘) (hi' : p ∈ T.domain I) : D.φ (D.coord p) ∈ I.domain h := by
    rw [← hv.2.1]; exact hi'
  have he (I : 𝓘) (hi' : p ∈ T.domain I) : l = ‖c' I p‖ * Real.sqrt (baseMetric h W I p) := by
    change l = ‖c I (D.coord p)‖ * Real.sqrt (I.metric h (W.inside p))
    rw [hv.2.1]; exact (hi I (hs I hi')).2.2
  have hL : l' p = l := (he (T.anchor p) (T.mem_anchor p)).symm
  have hsize : logFrameSize 0 (fun _ ↦ k) (D.normalCoord p.val) = logs D.axes (D.coord p)^k := by
    simpa only [BoxMarking.monomial,Pi.zero_apply,Real.rpow_zero,Finset.prod_const_one,one_mul]
      using! D.size hv.2.2 0 k
  refine ⟨?_,?_,by rw [hL,hsize]; exact hl,by rw [hL,hsize]; exact hl'⟩
  · intro I hm
    have hI := hi I (hs I hm)
    exact ⟨hI.1.comp hv.1,hI.2.1,hL.trans (he I hm)⟩
  · intro I K hI hK
    change c I (D.coord p) * baseFactor h W I K p = c K (D.coord p)
    rw [baseFactor_eq h W I K hI hK]
    have htr (x : P.O.ratPt) (e : W.inside p = x) (h₁ : x ∈ I.domain h) (h₂ : x ∈ K.domain h) :
        I.factor K h hI hK rfl = I.factor K h h₁ h₂ rfl := by subst x; rfl
    rw [htr _ hv.2.1 (hs I hI) (hs K hK)]
    exact hk I K _ _

theorem rationalBaseEstimate_of_unipotentAxes (hu : r.UnipotentBaseBoxes h a W) :
    RationalBaseEstimate h W := by
  intro y hy
  obtain ⟨D,c,l,K,k,hK,hh⟩ := r.zero_order_data h a W hu y hy
  refine ⟨D.eqn,D.n,D.normalCoord,c,l,0,fun _ ↦ k,fun _ ↦ k,K,K,1,one_pos,
    fun i ↦ ⟨0,by simp⟩,D.hol_normal,D.equation,hK,hK,?_⟩
  simpa only [Pi.zero_apply,neg_zero] using! hh

private theorem balanced_one_at (hu : r.UnipotentBaseBoxes h a W)
    (y : W.T.ratPt) (hy : y.val.support ∈ W.edge) : balancedAt h W 1 y := by
  let T := baseCocycle h W
  obtain ⟨D,c,l,K,k,hK,hh⟩ := r.zero_order_data h a W hu y hy
  rw [punct,Deng.away,eventually_comap,eventually_nhdsWithin_iff] at hh
  obtain ⟨U,hU,ho,hy'⟩ := mem_nhds_iff.mp (inter_mem (D.eqn.logLocus_mem D.hol_normal) hh)
  have hp (p : Ω) (hv : p.val ∈ U) := (hU hv).2 p.property p rfl
  obtain ⟨v,hr,hv⟩ := T.power_frame 1 (ho.preimage continuous_subtype_val) c
    (fun i p hv hi ↦ ⟨((hp p hv).1 i hi).1,((hp p hv).1 i hi).2.1⟩) (by
      intro i j p hv hi hj
      rw [pow_one]; exact (hp p hv).2.1 i j hi hj)
  have he (p : Ω) (hq : p.val ∈ U) : MetricCocycle.length (baseWeight h W ^ 1) v p = l p := by
    have hm : Real.sqrt (baseMetric h W (T.anchor p) p) =
        MetricCocycle.length (baseWeight h W) (T.frame (T.anchor p)) p := by
      rw [baseWeight_sq h W _ p (T.mem_anchor p),Real.sqrt_sq]
      exact mul_nonneg (norm_nonneg _) (baseWeight_pos h W p).le
    rw [MetricCocycle.length,hv _ p hq (T.mem_anchor p),pow_one,pow_one,norm_mul,mul_assoc,
      ((hp p hq).1 _ (T.mem_anchor p)).2.2,hm]; rfl
  refine ⟨U,v,ho,hy',hr,?_,?_⟩
  · intro z hz _ e
    apply (Slow.off_restrict_iff e (ho.mem_nhds hz) _).mpr
    refine D.eqn.slow_of_log_frame_bound W.snc.isClosed D.equation (hU hz).1 e
      (α := 0) (fun _ ↦ k) (fun _ ↦ le_rfl) hK (.of_forall fun p ↦ ?_)
    rw [he p.val p.property]; exact (hp p.val p.property).2.2.1
  · intro z hz _ e
    apply (Slow.off_restrict_iff e (ho.mem_nhds hz) _).mpr
    refine D.eqn.slow_of_log_frame_bound W.snc.isClosed D.equation (hU hz).1 e
      (α := 0) (fun _ ↦ k) (fun _ ↦ le_rfl) hK (.of_forall fun p ↦ ?_)
    rw [he p.val p.property]; exact (hp p.val p.property).2.2.2

/-- No denominator is needed. Every adapted model in every degree is balanced. -/
theorem balanced_of_unipotentAxes (hu : r.UnipotentBaseBoxes h a W)
    {B : W.T.X.Line} (hp : BasePower h W n B) : BalancedPower h W n B := by
  apply balanced_of_frames h W hp
  intro y hy
  simpa only [one_mul] using balancedAt_mul h W (r.balanced_one_at h a W hu y hy) n

end Positive.Active.SelectedFrame.Restriction

namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
  Deng.AlgebraicBlocks.FinitePresent Deng.GradedFrame
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "G₁" => X.r.griffithsLine h X.T.B
local notation "v₁" => X.r.resolvedWeight h X.W X.T.B

/-- From the local Griffiths gauges in the specified degree to a single
extension and all of its effective full-boundary modifications. -/
theorem griffiths_boundary_frames (hg : X.r.griffithsLogGauge h X.T.B) (n : ℕ) :
    ∃ A, X.r.MarkedTop h X.W X.T.B n A ∧ ∀ m : ℕ,
      LowerFrames D₁ ((G₁) ^ n) ((v₁) ^ n) ((Z₁).holLine cxPt (A * boundaryLine D₁ ^ m)) := by
  obtain ⟨A,hA⟩ := X.r.markedTop_of_gauge h X.W X.T.B hg n
  exact ⟨A,hA,lowerFrames_boundary_pow X.T.B.active_snc hA⟩

open GriffithsPatch
local notation "μ₁" => X.T.B.μ
local notation "E₁" => X.T.B.μ.hom ⁻¹' X.W.edge
local notation "ι₁" => forgetOff (Y := X.T.B.Z) (E := X.T.B.μ.hom ⁻¹' X.W.edge) X.T.B.boundary.subset
local notation "u₁" => baseWeight h X.W

/-- For separated omitted components we construct the marked extension itself.
For an arbitrary selection we compare any existing marked extension
with the pulled back line *on the compact model*, not just over the sheet. -/
theorem balanced_pullback {A : X.W.T.X.Line} (ha : BalancedPower h X.W n A) :
    (IsClosed (E₁ \ D₁) → X.r.MarkedTop h X.W X.T.B n ((μ₁).hom.lineMap A)) ∧
    ∀ N, X.r.MarkedTop h X.W X.T.B n N → N.Isomorphic ((μ₁).hom.lineMap A) := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := X.r.compare_powers h X.W X.T.B (v₁) (X.r.resolvedWeight_pos h X.W X.T.B)
    (X.r.resolvedWeight_sq h X.W X.T.B)
  have hj := X.T.B.selected_frames (hg n).1
  have hp := hf.pull_balanced X.W.snc (μ₁) (X.T.B.base_frames _)
  have he (p : Off (E₁)) : ((v₁) ^ n) ((ι₁) p) =
      ‖vals (g ^ n).val (X.T.B.sheetInv p)‖ * ((u₁) ^ n) (restrictMap (μ₁) X.W.edge p) := by
    have h' := (hg n).2 (X.T.B.sheetInv p)
    rw [X.T.B.sheetInv_base,show X.T.B.activeOpen (X.T.B.sheetInv p) = (ι₁) p from
      Subtype.ext (X.T.B.sheetInv_active p)] at h'
    exact h'
  have hiso : ∀ N, X.r.MarkedTop h X.W X.T.B n N → N.Isomorphic ((μ₁).hom.lineMap A) := by
    rintro N ⟨k,hk⟩
    have hc := X.r.griffiths_regularWeight h X.T.B (v₁) (X.r.resolvedWeight_pos h X.W X.T.B)
      (X.r.resolvedWeight_sq h X.W X.T.B) n
    have hn := hk.enlarge X.T.B.boundary.subset X.T.B.full_snc X.T.B.active_snc
      (fun p ↦ pow_pos (X.r.resolvedWeight_pos h X.W X.T.B p) n) hc
      (s := ((u₁) ^ n) ∘ restrictMap (μ₁) X.W.edge) hj he
    exact Prolongs.unique X.T.B.full_snc
      (fun p ↦ pow_pos (baseWeight_pos h X.W (restrictMap (μ₁) X.W.edge p)) n) ⟨_,hn⟩ hp
  refine ⟨fun hc ↦ ?_,hiso⟩
  have hf' := hp.frames_of_closed_diff X.T.B.full_snc X.T.B.boundary.subset hc hj he
  obtain ⟨N,hN⟩ := MetricCocycle.prolong X.T.B.active_snc _
    (fun p ↦ pow_pos (X.r.resolvedWeight_pos h X.W X.T.B p) n) hf'
  exact Prolongs.change_line hN (hiso N hN)

/-- Disjoint extras need no estimate upstairs. Otherwise use local
Griffiths log gauges, not a prescribed algebraization or a top comparison. -/
theorem markedTop_of_balanced {A : X.W.T.X.Line} (ha : BalancedPower h X.W n A)
    (hd : IsClosed (E₁ \ D₁) ∨ X.r.griffithsLogGauge h X.T.B) :
    X.r.MarkedTop h X.W X.T.B n ((μ₁).hom.lineMap A) := by
  obtain ⟨hfull,hiso⟩ := X.balanced_pullback h ha
  rcases hd with he | hg
  · exact hfull he
  · obtain ⟨N,hN⟩ := X.r.markedTop_of_gauge h X.W X.T.B hg n
    exact Prolongs.change_line hN (hiso N hN)

/-- One positive degree and one base line work for every multiple. The
boundary twist is taken only on the selected divisor. -/
theorem griffiths_pullback_frames (hg : RationalBaseEstimate h X.W)
    (hd : IsClosed (E₁ \ D₁) ∨ X.r.griffithsLogGauge h X.T.B) :
    ∃ (d : ℕ) (A : X.W.T.X.Line), 0 < d ∧ BalancedPower h X.W d A ∧ ∀ k : ℕ,
      X.r.MarkedTop h X.W X.T.B (d*k) (((μ₁).hom.lineMap A) ^ k) ∧ ∀ m : ℕ,
      LowerFrames D₁ ((G₁) ^ (d*k)) ((v₁) ^ (d*k))
        ((Z₁).holLine cxPt (((μ₁).hom.lineMap A) ^ k * boundaryLine D₁ ^ m)) := by
  obtain ⟨d,hd',hc⟩ := hg.clearing_degree h X.W
  obtain ⟨N,hN,-⟩ := baseFamily h X.W (hg.estimate h X.W)
  have ha : BalancedPower h X.W d (N d) := by simpa only [mul_one] using hc 1 _ (hN _)
  refine ⟨d,N d,hd',ha,fun k ↦ ?_⟩
  have hm := X.markedTop_of_balanced h (hc k _ (ha.powers h X.W k)) hd
  rw [map_pow] at hm
  exact ⟨hm,lowerFrames_boundary_pow X.T.B.active_snc hm⟩

/-- On the actual resolved curve, no estimate upstairs and no choice of
comparison line are needed, for *any* selection of boundary components. -/
theorem griffiths_curve_frames (hg : RationalBaseEstimate h X.W)
    (hd : topologicalKrullDim P.O.X = 1) :
    ∃ (d : ℕ) (A : X.W.T.X.Line), 0 < d ∧ BalancedPower h X.W d A ∧ ∀ k : ℕ,
      X.r.MarkedTop h X.W X.T.B (d*k) (((μ₁).hom.lineMap A) ^ k) ∧ ∀ m : ℕ,
      LowerFrames D₁ ((G₁) ^ (d*k)) ((v₁) ^ (d*k))
        ((Z₁).holLine cxPt (((μ₁).hom.lineMap A) ^ k * boundaryLine D₁ ^ m)) := by
  exact X.griffiths_pullback_frames h hg (.inl (closed_of_curve_boundary X.T.B.full_snc
    (X.curve_geometry hd).1.le Set.sdiff_subset))

section FixedSheet
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  FinitePatch.irr FinitePatch.ne

private theorem big_base_curve (hg : BaseEstimate h X.W)
    (hd : topologicalKrullDim P.O.X = 1) : BaseBig h X.W := by
  obtain ⟨x⟩ := MetricCocycle.exists_off X.W.snc
  have dy := (Resolved.etale_dim X.W.j).symm.trans hd
  have dc : cdim x.val = 1 := by
    rw [X.W.T.π.cdim_an]
    exact_mod_cast (X.W.T.π.rdim_eq_dim x.val.val.support).trans dy
  exact baseBig_of_curve h X.W hg dc

open Q478.Twelve.CentralPolarization PureFrameTate
variable {d : ℕ} {a : Cn d ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}

/-- In the unipotent curve case the *degree-one* Griffiths model is big,
and no clearing, growth, extension, positivity or top comparison is assumed.
The same line gives the metric marking in every degree, on any selection of
components of the resolved boundary. -/
theorem griffiths_unipotent_curve_frames (hu : X.r.UnipotentBaseBoxes h a X.W)
    (hd : topologicalKrullDim P.O.X = 1) :
    ∃ A : X.W.T.X.Line, Big A ∧ BalancedPower h X.W 1 A ∧ ∀ k : ℕ,
      X.r.MarkedTop h X.W X.T.B k (((μ₁).hom.lineMap A) ^ k) ∧ ∀ m : ℕ,
      LowerFrames D₁ ((G₁) ^ k) ((v₁) ^ k)
        ((Z₁).holLine cxPt (((μ₁).hom.lineMap A) ^ k * boundaryLine D₁ ^ m)) := by
  have hg := (X.r.rationalBaseEstimate_of_unipotentAxes h a X.W hu).estimate h X.W
  obtain ⟨U,hU,-⟩ := baseFamily h X.W hg
  have hA := X.r.balanced_of_unipotentAxes h a X.W hu (hU 1)
  have hpow (k : ℕ) : BasePower h X.W k (U 1 ^ k) := by
    simpa only [one_mul] using hA.powers h X.W k
  refine ⟨U 1,?_,hA,fun k ↦ ?_⟩
  · obtain ⟨n,B,hn,hB,hbig⟩ := X.big_base_curve h hg hd
    exact (hbig.of_isomorphic (BasePower.unique h X.W hB (hpow n))).of_pow hn
  · have hm := X.markedTop_of_balanced h (X.r.balanced_of_unipotentAxes h a X.W hu (hpow k))
      (.inl (closed_of_curve_boundary X.T.B.full_snc (X.curve_geometry hd).1.le Set.sdiff_subset))
    rw [map_pow] at hm
    exact ⟨hm,lowerFrames_boundary_pow X.T.B.active_snc hm⟩

private theorem positive_sheet : 0 < topologicalKrullDim X.T.B.Z.X := by
  have := Smooth.isReduced P.O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced P.O.X
  have := X.T.B.et
  have := X.T.B.irr
  have := X.T.B.inc
  exact (P.pos.trans_eq (Resolved.etale_dim (X.T.B.v ≫ X.T.π)).symm).trans_eq
    (Resolved.etale_dim X.T.B.w)

/-- A fixed compact line cannot absorb all large powers of a big Griffiths
line. This only uses an estimate downstairs; no upper bound on the sheet
and no compatibility between the markings in different degrees is needed. -/
theorem eventually_not_lowerFrames (hg : BaseEstimate h X.W) (hb : BaseBig h X.W)
    (T : HolLine (Z₁).ratPt) :
    ∀ᶠ n : ℕ in atTop, ¬ LowerFrames D₁ ((G₁) ^ n) ((v₁) ^ n) T := by
  have : Nontrivial X.T.B.Z.X := by
    rcases subsingleton_or_nontrivial X.T.B.Z.X with hs | hn
    · exact (X.positive_sheet.not_ge (topologicalKrullDim_zero_of_discreteTopology _)).elim
    · exact hn
  obtain ⟨N,e⟩ := AnalyticLine.algebraize (Z₁) T
  obtain ⟨U,hU,-⟩ := baseFamily h X.W hg
  filter_upwards [eventually_big_sheet h X.W X.T.B hg hb N] with n hbig
  intro hl
  have hn : X.r.LowerTop h X.W X.T.B n N := hl.change e.symm
  obtain ⟨i,hi,-⟩ := X.r.interior_of_opposite_bounds h X.W X.T.B
    (upper_of_power h X.W (hU n)) hn
  have he : Eff (N / (μ₁).hom.lineMap (U n)) := eff_iff_hom.mpr ⟨i,hi⟩
  have := IsProjective.isProper (Z₁).π
  exact not_big_one (Z₁).π (by simpa only [div_self'] using hbig (U n) (hU n) N he)

/-- Moving the weight window after choosing the tensor degree does not
avoid this obstruction: all its rank-one tops are the same up to isomorphism.
This does not rule out changing the representation or the sheet. -/
theorem eventually_no_weight_marking (hg : BaseEstimate h X.W) (hb : BaseBig h X.W) :
    ∀ᶠ n : ℕ in atTop, ∀ (j : ℤ) (b : X.WeightBounds h j) (t : X.WeightTop h j),
      ¬ LowerFrames D₁ ((G₁) ^ n) ((v₁) ^ n) (X.weightFlag h j b t).top := by
  by_cases ht : ∃ j, X.WeightTop h j
  · obtain ⟨k,hk⟩ := ht
    let x := hk.choose
    let a := X.profileStart h x
    let T := X.weightFlag h a (X.weightBounds_arbitrary h a) (X.normalized_top h x k hk)
    filter_upwards [X.eventually_not_lowerFrames h hg hb T.top] with n hn
    exact fun j b t hl ↦ hn (X.normalized_marking h x j t b hl)
  · exact .of_forall fun _ j _ t ↦ (ht ⟨j,t⟩).elim

/-- In dimension one, positivity follows from the same base estimate.
The obstruction is uniform over all top windows of this fixed representation. -/
theorem eventually_no_weight_marking_curve (hg : BaseEstimate h X.W)
    (hd : topologicalKrullDim P.O.X = 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (j : ℤ) (b : X.WeightBounds h j) (t : X.WeightTop h j),
      ¬ LowerFrames D₁ ((G₁) ^ n) ((v₁) ^ n) (X.weightFlag h j b t).top := by
  exact X.eventually_no_weight_marking h hg (X.big_base_curve h hg hd)

/-- In particular, even with only unipotent normal monodromy, the moving
metric extension above cannot be replaced by tops of the fixed representation. -/
theorem eventually_no_weight_marking_unipotent_curve (hu : X.r.UnipotentBaseBoxes h a X.W)
    (hd : topologicalKrullDim P.O.X = 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (j : ℤ) (b : X.WeightBounds h j) (t : X.WeightTop h j),
      ¬ LowerFrames D₁ ((G₁) ^ n) ((v₁) ^ n) (X.weightFlag h j b t).top :=
  X.eventually_no_weight_marking_curve h
    ((X.r.rationalBaseEstimate_of_unipotentAxes h a X.W hu).estimate h X.W) hd

end FixedSheet

variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "T₁" => X.weightFlag h j hb ht

/-- Test the line actually selected by the incidence flag, without
identifying its compactification with the metric extension. -/
theorem weight_top_iff_section {A : (Z₁).X.Line} (hm : X.r.MarkedTop h X.W X.T.B n A) :
    LowerFrames D₁ ((G₁) ^ n) ((v₁) ^ n) (T₁).top ↔
      ∃ s, ((T₁).top / (Z₁).holLine cxPt A).Reg s ∧ ∀ p : Off D₁, vals s p.val ≠ 0 :=
  lowerFrames_iff_section X.T.B.active_snc (fun p ↦ pow_pos (X.r.resolvedWeight_pos h X.W X.T.B p) n) hm

/-- Keep the actual flag, arrows and comparison in the descent. -/
def weightBlocks_of_section {A : (Z₁).X.Line} (hm : X.r.MarkedTop h X.W X.T.B n A)
    {s : (HolSheaf (Z₁).ratPt).Raw} (hs : ((T₁).top / (Z₁).holLine cxPt A).Reg s)
    (hne : ∀ p : Off D₁, vals s p.val ≠ 0) (ha : (T₁).Ambient) :
    Σ B : X.MarkedGrading h n, X.BlockComparison h ((T₁).grading ha (X.windowActive h j hb ht)) B :=
  X.weightBlocks h j hb ht ha (X.windowActive h j hb ht)
    (LowerFrames.of_section X.T.B.active_snc hm hs hne)

end Positive.Active.SelectedFrame.SectionModel
end
