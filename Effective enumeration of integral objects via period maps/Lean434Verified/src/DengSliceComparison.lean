import DengVolumeComparison

/-! # Localizing the top power of the first Chern form at a regular projective fibre

Use a bump of integral one in the target, rather than a current representing
an entire flag. A top form with integral zero is exact by the Kähler harmonic
projection. Thus one regular fibre suffices; no control of the map at its
branch points, or normalization of a singular fundamental class, is needed.

For a very ample line in dimension n, Bertini on the original scheme gives
n+1 sections with simple normal crossings. The fibre over [1:0:...:0] is
regular and computes the already defined `Morse.SliceCount`. In particular
`VeryAmpleVolumeBound` follows from purity; the positive multiplicative
constant is the volume of the fixed Fubini–Study target in this dimension.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Module Filter Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical OAI.NumberTheory.Vojta.Geometry.Volume
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

namespace Positive.Active.Deng.SmoothMetric
open Analytic.Form
open private constant_of_closed from DengBaseBigDim
open scoped ComplexOrder

section Integral
variable {X Y : Type} [TopologicalSpace X] [Plots X] [CManifold X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y] [CompactSpace Y]
  {n : ℕ} {f : X → Y}

/-- Top-degree exactness on a compact connected Kähler target, with the
actual integral used to measure the harmonic component. -/
theorem top_exact_of_integral_zero [PreconnectedSpace Y] (τ : KForm Y) (hd : PureDim Y n)
    (y : Y) {α : Form Y} (ha : α.HasDeg (2*(n:ℤ))) (hi : manifoldIntegral α = 0) :
    ∃ γ, d γ = α := by
  have hc : d α = 0 := ha.d.eq_zero_of_dim fun x _ => ⟨_,hd x,by omega⟩
  apply (τ.exact_iff hc).mp
  have ht := τ.P_deg ha
  have hz := manifoldIntegral_stokes (τ.K α)
  rw [τ.d_K_closed hc,map_sub,hi,zero_sub,neg_eq_zero] at hz
  have hw := τ.w_deg hd ht
  rw [sub_self] at hw
  have eq := constant_of_closed y hw (τ.d_harmonic (τ.harmonic_w hd (τ.P_mem α)))
  have h1 : weilForm (1 : Form Y) = 1 := by
    obtain ⟨β,hβ⟩ := (weilForm (X := Y)).surjective 1
    have e := weilForm_mul 1 β
    rwa [one_mul,hβ,mul_one,eq_comm] at e
  have hs : τ.S (τ.P α) = (τ.triple.weyl (τ.P α)).value y • (1 : Form Y) := by
    apply weilForm.injective
    rw [τ.weil_S,map_smul,h1,← eq]
  by_contra hne
  have hpos := (τ.metric_pos hne).ne'
  apply hpos
  rw [τ.metric_apply,hs,reverseForm_eq ht.bar,mul_smul_comm,mul_one,map_smul,map_smul,
    manifoldIntegral_bar,hz,map_zero,smul_zero,smul_zero]

/-- Pullback of global forms, with the domain and range fixed to the whole spaces. -/
abbrev topPull (f : X → Y) (hf : ∀ x, SmoothAt f x) : Form Y →ₐ[ℂ] Form X :=
  Form.pull f (fun x _ => hf x) (fun _ _ => trivial)

/-- Cut off a pullback on just one sheet. On this sheet the SAME target
coordinates and the SAME paired basis compute the two integrals. -/
private theorem integral_sheet (hf : ∀ x, SmoothAt f x) (e : Analytic.Chart X Y) (he : ⇑e = f)
    (c : Analytic.Chart Y (Cn n)) {K : Set Y} (hk : IsCompact K) (hs : K ⊆ c.source)
    (ht : K ⊆ e.target) {β : Form Y} (hb : β.SupportedIn K) :
    ∃ γ : Form X, γ.SupportedIn e.source ∧ manifoldIntegral γ = manifoldIntegral β ∧
      ∀ x ∈ e.source, γ.EqAt (topPull f hf β) x := by
  subst f
  let L := e.symm '' K
  have hl : IsCompact L := hk.image_of_continuousOn fun _ h =>
    (e.symm.continuousAt (ht h)).continuousWithinAt
  have sub : L ⊆ e.source := image_subset_iff.mpr fun _ h => e.map_target (ht h)
  obtain ⟨q,hq,hqsub,_,hone⟩ := exists_bump_closed hl.isClosed (e.open_source.mem_nhdsSet.mpr sub)
  let γ : Form X := ofFun (fun x => (q x : ℂ)) (fun x _ => (hq x).ofReal) * topPull e hf β
  have hz : γ.SupportedIn L := by
    rintro x hx _ p t hpt h
    subst x
    dsimp only [γ]
    rw [eval_mul, eval_ofFun (Tests.top h),eval_zero]
    by_cases hx' : (p t) ∈ e.source
    · have hne : e (p t) ∉ K := fun hmem => hx ⟨_,hmem,e.left_inv hx'⟩
      rw [topPull,eval_pull (Tests.top h), (hb _ hne).eval_eq_zero (p := e ∘ p) (t := t), mul_zero]
    · have h0 : q (p t) = 0 := by_contra fun hne => hx' (hqsub (subset_closure hne))
      rw [h0,Complex.ofReal_zero,map_zero,zero_mul]
  have eq (x : X) (hx : x ∈ e.source) : γ.EqAt (topPull e hf β) x := by
    rintro _ p t hpt h
    subst x
    dsimp only [γ]
    rw [eval_mul,eval_ofFun (Tests.top h)]
    by_cases hx' : e (p t) ∈ K
    · have ho : q (p t) = 1 := (eventually_nhdsSet_iff_forall.mp hone (p t)
        (show (p t) ∈ L from ⟨_,hx',e.left_inv hx⟩)).self_of_nhds
      rw [ho,Complex.ofReal_one,map_one,one_mul]
    · rw [topPull,eval_pull (Tests.top h), (hb _ hx').eval_eq_zero (p := e ∘ p) (t := t),mul_zero]
  refine ⟨γ,hz.mono sub,?_,eq⟩
  have sc : L ⊆ (e.trans c).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨e.map_target (ht hz),show e (e.symm z) ∈ c.source by rw [e.right_inv (ht hz)]; exact hs hz⟩
  have im : (e.trans c) '' L = c '' K := by
    ext z
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,by rw [RegChart.coe_trans,Function.comp_apply,e.right_inv (ht hw)]⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨_,⟨w,hw,rfl⟩,by rw [RegChart.coe_trans,Function.comp_apply,e.right_inv (ht hw)]⟩
  obtain ⟨b,hb'⟩ := exists_paired (Cn n)
  rw [manifoldIntegral_eq _ hb' hl sc hz,manifoldIntegral_eq _ hb' hk hs hb,im]
  apply MeasureTheory.setIntegral_congr_fun (compact_chart _ hk hs).measurableSet
  rintro _ ⟨w,hw,rfl⟩
  have hc := c.map_source (hs hw)
  have he : c.symm (c w) ∈ e.target := by rw [c.left_inv (hs hw)]; exact ht hw
  have hcw : c w ∈ (e.trans c).target := ⟨hc,he⟩
  have sm := (e.trans c).symm.smoothAt hcw
  have heq : γ.eval (e.trans c).symm (c w) = (topPull e hf β).eval (e.trans c).symm (c w) :=
    eq _ (e.map_target he) rfl sm
  dsimp only
  rw [heq,topPull,eval_pull (Tests.top sm),RegChart.coe_trans_symm]
  exact congrArg (Analytic.Ext.eval b) (eval_congr β ((c.symm.continuousAt hc).eventually
    (e.eventually_right_inv he)))

/-- A chartwise regular fibre, not a global covering assumption. The source
need not be connected. Compactness excludes stray sheets over a smaller ball. -/
private theorem integral_bump (hf : ∀ x, SmoothAt f x) (hd : PureDim Y n) (y : Y)
    (hfin : (f ⁻¹' {y}).Finite) (het : ∀ x, f x = y → HolIsoAt f x) :
    ∃ β : Form Y, β.HasDeg (2*(n:ℤ)) ∧ manifoldIntegral β = 1 ∧
      manifoldIntegral (topPull f hf β) = (Nat.card (f ⁻¹' {y}) : ℂ) := by
  classical
  let I := f ⁻¹' {y}
  let := hfin.fintype
  obtain ⟨U,hu,dis⟩ := hfin.t2_separation
  obtain ⟨c,hc⟩ := hd y
  choose e hx he hs using fun i : I => (het i i.property).exists_chart_subset
    ((hu i).2.mem_nhds (hu i).1)
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  let V := ⋃ i : I, (e i).source
  have hv : (f '' Vᶜ)ᶜ ∈ 𝓝 y := by
    apply (cont.isClosedMap _ (isOpen_iUnion (fun i => (e i).open_source)).isClosed_compl).isOpen_compl.mem_nhds
    rintro ⟨x,hx',hxy⟩
    exact hx' (mem_iUnion.mpr ⟨⟨x,hxy⟩,hx _⟩)
  have ht : (⋂ i : I, (e i).target) ∈ 𝓝 y := by
    apply (isOpen_iInter_of_finite (fun i => (e i).open_target)).mem_nhds
    exact mem_iInter.mpr fun i => by
      have h := (e i).map_source (hx i)
      rwa [he i,show f i = y from i.property] at h
  obtain ⟨K,hk,ck,β,dg,hb,h1⟩ := exists_manifoldIntegral_one hd
    (inter_mem (c.open_source.mem_nhds hc) (inter_mem ht hv))
  choose γ supp eq val using fun i : I => integral_sheet hf (e i) (he i) c ck
    (fun _ h => (hk h).1) (fun _ h => mem_iInter.mp (hk h).2.1 i) hb
  have sum : (∑ i : I, γ i) = topPull f hf β := by
    ext _ p t hp
    rw [eval_sum]
    by_cases hm : p t ∈ V
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hm
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact val i _ hi rfl hp.smoothAt
      intro j _ hne
      exact (supp j (p t) (fun hj => disjoint_left.mp (dis i.property j.property
        (fun h => hne (Subtype.ext h.symm))) (hs i hi) (hs j hj))).eval_eq_zero
    · have hne : f (p t) ∉ K := fun h => (hk h).2.2 ⟨_,hm,rfl⟩
      rw [topPull,eval_pull hp,(hb _ hne).eval_eq_zero (p := f ∘ p) (t := t)]
      exact Finset.sum_eq_zero fun i _ =>
        (supp i (p t) (fun h => hm (mem_iUnion.mpr ⟨i,h⟩))).eval_eq_zero
  refine ⟨β,dg,h1,?_⟩
  rw [← sum,map_sum]
  simp only [eq,h1,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
  rfl

/-- Degree formula for an arbitrary top form using only ONE regular value.
There is no positivity, trace, or fibre-size comparison hypothesis. -/
theorem integral_topPull_regular [PreconnectedSpace Y] (τ : KForm Y) (hd : PureDim Y n)
    (hf : ∀ x, SmoothAt f x) (y : Y) (hfin : (f ⁻¹' {y}).Finite)
    (het : ∀ x, f x = y → HolIsoAt f x) {α : Form Y} (ha : α.HasDeg (2*(n:ℤ))) :
    manifoldIntegral (topPull f hf α) = (Nat.card (f ⁻¹' {y}) : ℂ) * manifoldIntegral α := by
  obtain ⟨β,dg,hb,he⟩ := integral_bump hf hd y hfin het
  obtain ⟨γ,hγ⟩ := top_exact_of_integral_zero τ hd y (ha.sub (dg.smul (manifoldIntegral α)))
    (by rw [map_sub,map_smul,hb,smul_eq_mul,mul_one,sub_self])
  have h := manifoldIntegral_stokes (topPull f hf γ)
  rw [topPull,d_pull,hγ,map_sub,map_smul,map_sub,map_smul,sub_eq_zero] at h
  exact h.trans (by rw [smul_eq_mul,mul_comm]; exact congrArg (· * _) he)
end Integral

section Projective
open AlgebraicGeometry.PSpace TopologicalSpace
open private FS.exists_form from OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Metric
open private FubiniStudy.U from OAI.NumberTheory.Transcendence.Geo.Kahler.Projective

/-- The metric part of OAI's `FS.reference` for a base-point-free system.
There is no immersion or point-separation assumption: the projection may
ramify away from the fibre used in the degree calculation. -/
theorem exists_projection_metric (ι : Type) [Fintype ι] :
    ∃ ω : KForm (CP ι), ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
      {L : HolLine Y} {g : Y → CP ι} (h : BySections L g),
      (frames L).HasMetric (topPull g (fun x => (h.holAt x).smoothAt) ω.form) := by
  obtain ⟨ω,hω⟩ := FS.exists_form (ι := ι)
  refine ⟨ω, ?_⟩
  intro Y _ _ _ L g h
  have hg := h.holAt
  obtain ⟨t,ht,rep⟩ := h
  let H := frames L
  let s i := vals (t i)
  have hs (i : ι) : H.IsSection (s i) := vals_section (ht i)
  let φ y := Real.log (∑ j, ‖s j y‖ ^ 2)
  refine ⟨φ, ?_⟩
  intro x f hx
  obtain ⟨i,hi⟩ := exists_inChart (g x)
  obtain ⟨u,du,dd,val⟩ := hω i
  have ct : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  let V : Opens Y := H.dom f ⊓ ⟨_, (FubiniStudy.U i).isOpen.preimage ct⟩
  have hol : HolOn g V := fun y _ => hg y
  have m : Set.MapsTo g V (FubiniStudy.U i) := fun _ h => h.2
  have ne y (hy : y ∈ V) : s i y ≠ 0 := ((rep y).inChart_iff.mp hy.2).ne_zero
  have p : Potential φ (s i) (pull g hol.smoothOn m u) := by
    refine ⟨du.pull _ _, fun y hy => ?_⟩
    rw [value_pull _ hy, val _ (m hy)]
    unfold φ lns
    have pos : 0 < ∑ j, ‖normVec i (g y) j‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        by rw [InChart.normVec_self hy.2, norm_one]; exact pow_pos one_pos _⟩
    have eq : ‖s i y‖ ^ 2 * (∑ j, ‖normVec i (g y) j‖ ^ 2) = ∑ j, ‖s j y‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← mul_pow, ← norm_mul]
        exact congrArg (fun z => ‖z‖ ^ 2) ((rep y).mul_normVec hy.2 j)
    rw [← eq, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (ne y hy))) pos.ne',
      add_sub_cancel_left]
  obtain ⟨v,dv,e⟩ := p.change_frame ne (fun _ h => H.ne_zero h.1)
    (fun _ h => hs i _ _ h.1)
  refine ⟨V, v, ⟨hx,hi⟩, dv.deg, dv.eq, e.trans ?_⟩
  rw [ddbar, dbar_pull hol, del_pull hol, ← map_smul, ← ddbar, dd, pull_restr]
  dsimp only [topPull]
  erw [restr_pull]

/-- One universal projective factor works for every generated line and
for every smooth metric on it, not only for the pullback metric. -/
theorem exists_projective_factor (n : ℕ) :
    ∃ c : ℂ, 0 < c ∧ ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y]
      [CompactSpace Y] {L : HolLine Y} {g : Y → CP (Fin (n+1))}, BySections L g →
      ∀ y, (g ⁻¹' {y}).Finite → (∀ x, g x = y → HolIsoAt g x) →
      ∀ α, (frames L).HasMetric α →
        manifoldIntegral (α ^ n) = (Nat.card (g ⁻¹' {y}) : ℂ) * c := by
  obtain ⟨ω,hω⟩ := exists_projection_metric (Fin (n+1))
  have hp : PureDim (CP (Fin (n+1))) n := by simpa using CP.pureDim (Fin (n+1))
  refine ⟨manifoldIntegral (ω.form ^ n), ?_, ?_⟩
  · let x : CP (Fin (n+1)) := PSpace.ofChart 0 0
    obtain ⟨e,he⟩ := hp x
    have hs : Semipositive ω.form := fun _ a z hz v hv =>
      (posCone_of (strict_kform ω a z hz) v hv).le
    exact integral_pow_pos_of_strictAt hp ω (curvature_kform ω) hs (x := x)
      ⟨_,e,he,posCone_of (strict_kform ω e _ (e.map_source he))⟩
  intro Y _ _ _ _ _ L g hg y hf he α ha
  rw [metric_mass_eq ha (hω hg) n, ← map_pow]
  exact integral_topPull_regular ω hp _ y hf he (by rw [mul_comm]; exact ω.deg.pow n)

end Projective

/-! ## Choose all the hyperplanes on the original scheme -/
namespace Projection
open Scheme.IdealSheafData
section Algebraic
variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} {π : X ⟶ Sp k}
  [IsProjective π] [Smooth π] {A : X.Line} {n : ℕ}

/-- Successive Bertini choices *on X*, not on smaller schemes: this gives
actual global coordinates of a single map to projective space. -/
theorem snc_sections (ha : A.IsVeryAmple π) (m : ℕ) :
    ∃ (D : Fin m → X.IdealSheafData) (s : Fin m → X.Raw),
      π.SNC D ∧ ∀ i, Cuts (D i) A (s i) := by
  induction m with
  | zero => exact ⟨fun _ => ⊤, fun _ => 0, Scheme.Hom.snc_empty.mpr inferInstance,
      fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨D,s,h,hs⟩ := ih
    have := IsProjective.isProper π
    obtain ⟨ι,_,t,ht,_⟩ := LineBundle.isVeryAmple_iff.mp ha
    let := Fintype.ofFinite ι
    obtain ⟨c,I,hI,hb⟩ := (h.bertini A.reg_zero ht.reg (ht.hasCoords.jetSeparatesAt π)).exists
    let a : X.Raw := ∑ i, π.spCoord (c i) * t i
    have hc : Cuts I A a := ⟨π.reg_sum_spCoord ht.reg c, by simpa only [zero_add] using hI⟩
    refine ⟨_, (fun o : Option (Fin m) => o.elim a s) ∘ finSuccEquiv m,
      hb.restrict (finSuccEquiv m).injective, fun j => ?_⟩
    simp only [Function.comp_apply]
    cases finSuccEquiv m j with
    | none => exact hc
    | some i => exact hs i

omit [IsAlgClosed k] [IsProjective π] [Smooth π] in
/-- No common base point: an active set of size n+1 would contradict
independence of its parameters in dimension n. -/
theorem generates (hp : Numerical.Pure π n) {D : Fin (n+1) → X.IdealSheafData}
    {s : Fin (n+1) → X.Raw} (h : π.SNC D) (hs : ∀ i, Cuts (D i) A (s i)) :
    A.Generates s := by
  refine ⟨fun i => (hs i).reg, fun x => ?_⟩
  by_contra! he
  have hx : x ∈ (⨆ j, D (id j)).support := by
    simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf]
    exact fun j => not_not.mp (fun hj => he _ ((hs j).isUnit_iff.mpr hj))
  obtain ⟨_,hc,_,_⟩ := (h.sncAt x).exists_coord_range Function.injective_id hx
  have := hc.card_le
  simp [hp x] at this

/-- Points of the scheme-theoretic intersection, before passing to complex points. -/
def locus (D : Fin n → X.IdealSheafData) : Set X := {x | ∀ i, x ∈ (D i).support}

omit [IsAlgClosed k] in
/-- The common zero locus of the n sections gives exactly a `SliceCount`.
All its points are closed. This also handles empty and disconnected strata. -/
theorem locus_count (hp : Numerical.Pure π n) {D : Fin n → X.IdealSheafData}
    {s : Fin n → X.Raw} (h : π.SNC D) (hs : ∀ i, Cuts (D i) A (s i)) :
    (locus D).Finite ∧ (∀ x ∈ locus D, IsClosed {x}) ∧
      Morse.SliceCount π A n (Nat.card (locus D)) := by
  induction n generalizing X with
  | zero =>
    have hx : DiscreteTopology X ∧ Finite X := by
      rcases isEmpty_or_nonempty X with he|he
      · exact ⟨inferInstance, inferInstance⟩
      exact discrete_of_dim π (by rw [hp.dim]; simp)
    obtain ⟨_,_⟩ := hx
    have e : locus D = univ := eq_univ_of_forall fun _ i => Fin.elim0 i
    rw [e, Nat.card_congr (Equiv.Set.univ X)]
    exact ⟨finite_univ,fun _ _ => isClosed_discrete _, .zero⟩
  | succ n ih =>
    let j := (D 0).subschemeι
    let E := fun i : Fin n => (D i.succ).comap j
    have he : (j ≫ π).SNC E := h.stratum_range (e := fun _ : Unit => 0)
      (Function.injective_of_subsingleton _) (Fin.succ_injective n)
      (fun _ i => (Fin.succ_ne_zero i).symm) (by rw [iSup_const]; exact (D 0).ker_subschemeι)
    have := he.smooth
    have := IsProjective.of_isClosedImmersion j
    have hy : Numerical.Pure (j ≫ π) n := by
      intro y
      have e := (h.sncAt (j y)).rdim_stratum_range (i := j)
        (e := fun _ : Unit => 0) (Function.injective_of_subsingleton _)
        (by rw [iSup_const]; exact (D 0).ker_subschemeι)
      rw [hp _, Nat.card_unique] at e
      exact Nat.succ.inj e.symm
    obtain ⟨hfin,hcl,hc⟩ := ih hy he (fun i => (hs i.succ).comap j)
    have eq (y : (D 0).subscheme) : y ∈ locus E ↔ j y ∈ locus D := by
      simp only [locus,mem_ofPred_eq,E,support_comap]
      constructor
      · intro hm i
        cases i using Fin.cases with
        | zero => exact (D 0).range_subschemeι.le ⟨y,rfl⟩
        | succ i => exact hm i
      · exact fun hm i => hm i.succ
    have bij : BijOn j (locus E) (locus D) := by
      refine ⟨fun y => (eq y).mp, j.isClosedEmbedding.injective.injOn, fun x hx => ?_⟩
      have hx' : x ∈ range j := (D 0).range_subschemeι.ge (hx 0)
      obtain ⟨y,rfl⟩ := hx'
      exact ⟨y,(eq y).mpr hx,rfl⟩
    refine ⟨bij.finite_iff_finite.mp hfin, ?_, ?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := bij.surjOn hx
      simpa using j.isClosedEmbedding.isClosedMap _ (hcl y hy)
    · rw [← Nat.card_congr (bij.equiv _)]
      have hj : Cut j A (s 0) := ⟨by rw [show j.ker = D 0 from (D 0).ker_subschemeι]; exact hs 0,
        fun x => isRegular_iff_mem_nonZeroDivisors.mpr ((hs 0).regular (h.isCartier 0) x)⟩
      exact .step hj hy hc
end Algebraic

section ComplexFibre
open AlgebraicGeometry.PSpace
variable {X : SchFT ℂ} {A : X.X.Line} {n : ℕ}
  {D : Fin (n+1) → X.X.IdealSheafData} {s : Fin (n+1) → X.X.Raw}

/-- The point [1:0:...:0], including the case of projective 0-space. -/
def origin (n : ℕ) : CP (Fin (n+1)) := ofChart 0 0

abbrev pointMap (hs : A.Generates s) (x : X.ratPt) : CP (Fin (n+1)) := hs.hom.pt x.val

theorem bySections (hs : A.Generates s) :
    BySections (X.holLine cxPt A) (pointMap (X := X) hs) := by
  refine ⟨_, fun i => holReg X cxPt (hs.reg i), fun x => ?_⟩
  simp only [vals_hol]
  exact hs.hasCoords.rep x.val

/-- The projective fibre is exactly the simultaneous vanishing of the
remaining sections at the scheme support. -/
theorem fibre_iff (hs : A.Generates s) (hcut : ∀ i, Cuts (D i) A (s i)) (x : X.ratPt) :
    pointMap hs x = origin n ↔ x.val.support ∈ locus (D ∘ Fin.succ) := by
  have hr := hs.hasCoords.rep x.val
  have van (j : Fin (n+1)) : x.val.eval (s j) = 0 ↔ x.val.support ∈ (D j).support := by
    exact not_iff_not.mp ((x.val.eval_ne_zero_iff _).trans (hcut j).isUnit_iff)
  constructor
  · intro e i
    apply (van i.succ).mp
    change hs.hom.pt x.val = ofChart 0 0 at e
    rw [e] at hr
    have h := hr.mul_normVec (inChart_ofChart 0 0) i.succ
    rw [normVec_ofChart_coe _ (⟨i.succ,Fin.succ_ne_zero _⟩ : {j : Fin (n+1) // j ≠ 0}),
      Pi.zero_apply, mul_zero] at h
    exact h.symm
  · intro hx
    have hz (j : Fin (n+1)) (hj : j ≠ 0) : x.val.eval (s j) = 0 := by
      obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      exact (van _).mpr (hx i)
    have h0 : InChart (hs.hom.pt x.val) 0 := by
      obtain ⟨i,hi⟩ := hr.unimod.exists_isUnit
      have e : i = 0 := by_contra fun hne => hi.ne_zero (hz i hne)
      subst i
      exact hr.inChart_iff.mpr hi
    have e : (fun j : {j : Fin (n+1) // j ≠ 0} => normVec 0 (hs.hom.pt x.val) j.val) = 0 := by
      funext j
      apply mul_left_cancel₀ (hr.inChart_iff.mp h0).ne_zero
      rw [hr.mul_normVec h0, hz j j.property, Pi.zero_apply, mul_zero]
    exact h0.ofChart_normVec.symm.trans (congrArg (PSpace.ofChart 0) e)

/-- A full system of local parameters at every point over the origin.
The chart functions are pullbacks of the genuine projective ratios. -/
theorem regular_fibre (hp : Numerical.Pure X.π n) (hs : A.Generates s) (h : X.π.SNC D)
    (hcut : ∀ i, Cuts (D i) A (s i)) (x : X.ratPt) (hx : pointMap hs x = origin n) :
    HolIsoAt (pointMap (X := X) hs) x := by
  let g := pointMap (X := X) hs
  let J := {j : Fin (n+1) // j ≠ 0}
  let z (j : J) := hs.hom.rawMap ((PSpace (Fin (n+1))).rawOf (PSpace.chart 0) (ratio 0 j.val))
  have hi : InChart (g x) 0 := by rw [show g x = origin n from hx]; exact inChart_ofChart ..
  have hx' : hs.hom x.val.support ∈ PSpace.chart 0 := by
    rw [← Scheme.pt.support_pt]; exact inChart_iff.mp hi
  have hz (j : J) : X.X.RegAt x.val.support (z j) :=
    ((PSpace (Fin (n+1))).regOn_rawOf _ _ _ hx').map hs.hom _
  have h0 := (hs.hasCoords.mem_chart 0 x.val.support).mp hx'
  have hxD : x.val.support ∈ (⨆ j : J, D j.val).support := by
    simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf]
    intro j
    obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero j.property
    rw [← hi]
    exact (fibre_iff hs hcut x).mp hx i
  have coord : X.π.Coord x.val.support (fun j : J => z j x.val.support) := by
    apply (h.sncAt _).coord_of_span (e := fun j : J => j.val) Subtype.val_injective hxD
    rw [stalk_iSup, Ideal.span_range_eq_iSup]
    refine iSup_congr fun j => ?_
    rw [(hcut j.val).stalk, ← hs.hasCoords.mul_germ_ratio 0 j.val _ hx',
      Ideal.span_singleton_mul_left_unit h0]
    dsimp only [z]
    rw [Scheme.Hom.rawMap_apply, Scheme.rawOf_apply _ _ hx']
  have chart := coord.chart (by rw [hp _, ← Nat.card_congr (finSuccAboveEquiv (0 : Fin (n+1)))]; simp)
  have he : HolIsoAt ((CP.chart 0) ∘ g) x := by
    apply (chart.holIsoAt_an (x := x) z hz).congr
    filter_upwards [((bySections hs).holAt x).continuousAt.eventually (CP.eventually_inChart hi)] with y hy
    funext j
    exact (Scheme.pt.eval_pt _ _ _).symm.trans (hy.normVec_eq_eval j.val).symm
  refine (((CP.chart 0).symm.holIsoAt ((CP.chart 0).map_source hi)).comp (f := (CP.chart 0) ∘ g) he).congr ?_
  exact ((bySections hs).holAt x).continuousAt.eventually ((CP.chart 0).eventually_left_inv hi)

/-- The only regular value needed for the integral formula is obtained
from the Bertini system. Its actual (unweighted) fibre counts the cuts. -/
theorem exists_regular_projection [Smooth X.π] [IsProjective X.π]
    (hp : Numerical.Pure X.π n) (ha : A.IsVeryAmple X.π) :
    ∃ g : X.ratPt → CP (Fin (n+1)), BySections (X.holLine cxPt A) g ∧
      (g ⁻¹' {origin n}).Finite ∧ (∀ x, g x = origin n → HolIsoAt g x) ∧
      Morse.SliceCount X.π A n (Nat.card (g ⁻¹' {origin n})) := by
  obtain ⟨D,s,h,hcut⟩ := snc_sections ha (n+1)
  have hs := generates hp h hcut
  obtain ⟨hf,hcl,hc⟩ := locus_count hp (h.restrict (Fin.succ_injective n)) (fun i => hcut i.succ)
  let g := pointMap (X := X) hs
  have bij : BijOn (fun x : X.ratPt => x.val.support) (g ⁻¹' {origin n}) (locus (D ∘ Fin.succ)) := by
    refine ⟨fun x => (fibre_iff hs hcut x).mp, X.support_injective.injOn, fun z hz => ?_⟩
    obtain ⟨x,rfl⟩ := SFT.exists_ratPt (X := X) (hcl z hz)
    exact ⟨x,(fibre_iff hs hcut x).mpr hz,rfl⟩
  refine ⟨g,bySections hs,bij.finite_iff_finite.mpr hf,regular_fibre hp hs h hcut,?_⟩
  rwa [Nat.card_congr (bij.equiv _)]

end ComplexFibre
end Projection

section Comparison
attribute [local instance] IsProjective.isProper

/-- In each dimension the *same* positive real factor works for all smooth projective
schemes, all very ample lines, all flags counted by `SliceCount`, and all
metric representatives. We need not evaluate the projective factor as 1. -/
theorem exists_slice_mass_factor (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π], Numerical.Pure X.π n →
      ∀ A : X.X.Line, A.IsVeryAmple X.π → ∀ t, Morse.SliceCount X.π A n t →
      ∀ α, (frames (X.holLine cxPt A)).HasMetric α →
        manifoldIntegral (α ^ n) = (t : ℂ) * c := by
  obtain ⟨c,cp,hc⟩ := exists_projective_factor n
  refine ⟨c.re,(Complex.pos_iff.mp cp).1,?_⟩
  intro X _ _ hp A ha t ht α hα
  obtain ⟨g,hg,hf,he,hs⟩ := Projection.exists_regular_projection hp ha
  have e : Nat.card (g ⁻¹' {Projection.origin n}) = t := by
    exact_mod_cast (hs.leading ha).unique (ht.leading ha)
  rw [← e, show (c.re : ℂ) = c from Complex.ext rfl (Complex.pos_iff.mp cp).2]
  exact hc hg _ hf he α hα

/-- The former Chern-to-Hilbert comparison assumption is a theorem. The
bound only depends on dimension, not on the very ample embedding. -/
theorem veryAmpleVolumeBound_of_pure {X : SchFT ℂ} [Smooth X.π] [IsProjective X.π]
    {n : ℕ} (hp : Numerical.Pure X.π n) : VeryAmpleVolumeBound X n := by
  obtain ⟨c,cp,hc⟩ := exists_slice_mass_factor n
  refine ⟨c,cp,?_⟩
  intro A ha μ hμ
  obtain ⟨t,ht⟩ := Morse.exists_sliceCount hp ha
  obtain ⟨α,_,hα⟩ := (frames (X.holLine cxPt A)).metric
  refine ⟨α,hα,?_⟩
  rw [hc X hp A ha t ht α hα, hμ.unique (ht.leading ha), Int.cast_natCast,
    mul_comm (t : ℂ), Complex.re_ofReal_mul, Complex.natCast_re]

variable (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π] [IsIntegral X.X]
  {L : X.X.Line} {ω : KForm X.ratPt}

/-- On an integral model no dimension hypothesis is required for the
window criterion. Dimension zero is dealt with algebraically. -/
theorem big_of_window (hw : WindowApprox (X.holLine cxPt L) ω) : Big L := by
  obtain ⟨n,hp⟩ := exists_pure X.π
  cases n with
  | zero =>
    obtain ⟨_,_⟩ := discrete_of_dim X.π (by rw [hp.dim]; simp)
    have : Subsingleton X.X := Set.subsingleton_univ_iff.mp isPreconnected_univ.subsingleton
    exact big_of_subsingleton L
  | succ n => exact big_of_windowApprox X hp (veryAmpleVolumeBound_of_pure hp) hw

/-- A smooth semipositive metric with one positive definite point now
suffices, with no numerical or mixed-volume hypothesis. -/
theorem big_of_semipositive_strictAt {α : Form X.ratPt}
    (hm : (frames (X.holLine cxPt L)).HasMetric α) (hs : Semipositive α)
    {x : X.ratPt} (hx : StrictAt α x) : Big L := by
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨τ,_⟩ := FS.reference (ι := ι)
  exact big_of_window X (windowApprox_of_strictAt (kform X cxPt i τ) hm hs hx)

end Comparison

#print axioms top_exact_of_integral_zero
#print axioms integral_topPull_regular
#print axioms exists_projection_metric
#print axioms exists_projective_factor
#print axioms Projection.snc_sections
#print axioms Projection.generates
#print axioms Projection.locus_count
#print axioms Projection.fibre_iff
#print axioms Projection.regular_fibre
#print axioms Projection.exists_regular_projection
#print axioms exists_slice_mass_factor
#print axioms veryAmpleVolumeBound_of_pure
#print axioms big_of_window
#print axioms big_of_semipositive_strictAt
end Positive.Active.Deng.SmoothMetric

/-! ## Application to the marked extensions in §4.3 -/
open Bridge434.Cech OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Deng Deng.MetricCocycle Deng.SmoothMetric Deng.SatSingular
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

namespace SelectedFrame.GriffithsPatch
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec IsProjective.isProper
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)

/-- The actual Griffiths lower bound, now in numbers of points of algebraic
slices. The growth constant is fixed even before the boundary twist `T`,
and the projective twist `Q` is chosen before the marked degree and line. -/
theorem periodForm_slice_lower {m : ℕ} (hp : Numerical.Pure W.T.π (m+1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : W.T.X.Line, ∃ Q : W.T.X.Line, Q.IsVeryAmple W.T.π ∧
      ∀ (d : ℕ) (A : W.T.X.Line), 0 < d → BasePower h W d A → HasEdgeMetric W (T * A) →
        (Q * A).IsVeryAmple W.T.π ∧ ∀ t, Morse.SliceCount W.T.π (Q * A) (m+1) t →
          c * (d:ℝ)^(m+1) ≤ (t:ℝ) := by
  obtain ⟨C,hC,test⟩ := periodForm_veryAmple_lower h W hp
  obtain ⟨k,hk,eq⟩ := exists_slice_mass_factor (m+1)
  refine ⟨C / k,div_pos hC hk,fun T => ?_⟩
  obtain ⟨Q,hq,bound⟩ := test T
  refine ⟨Q,hq,fun d A hd ha he => ?_⟩
  obtain ⟨hv,hl⟩ := bound d A hd ha he
  refine ⟨hv,fun t ht => ?_⟩
  obtain ⟨α,_,hα⟩ := (frames (W.T.holLine cxPt (Q * A))).metric
  have lo := hl α hα
  rw [eq W.T hp _ hv t ht α hα,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.natCast_re] at lo
  rwa [div_mul_eq_mul_div,div_le_iff₀ hk]

/-- The smooth case does not require an independent curvature or volume test. -/
theorem SmoothMarked.big {d : ℕ} {A : W.T.X.Line} {α : Form W.T.ratPt}
    (hs : SmoothMarked h W d A α) (hd : 0 < d) : Big A := by
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  have : Nonempty W.T.ratPt := ⟨p.val⟩
  obtain ⟨y,hy⟩ := (hs.dense_strict h W hd).nonempty
  exact big_of_semipositive_strictAt W.T (hs.hasMetric h W) (hs.semipositive h W hd) hy

/-- No dimensional, Hilbert, or Chern comparison input is needed for the
boundary metric criterion, even for markings selected one at a time. -/
theorem eventually_big_from_edge (T : W.T.X.Line) :
    ∀ᶠ d : ℕ in atTop, ∀ A : W.T.X.Line, BasePower h W d A → HasEdgeMetric W (T * A) → Big A := by
  obtain ⟨n,hp⟩ := exists_pure W.T.π
  cases n with
  | zero =>
    obtain ⟨_,_⟩ := discrete_of_dim W.T.π (by rw [hp.dim]; simp)
    have : Subsingleton W.T.X := Set.subsingleton_univ_iff.mp isPreconnected_univ.subsingleton
    exact .of_forall fun _ A _ _ => big_of_subsingleton A
  | succ n => exact eventually_big_of_edgeMetric h W hp (veryAmpleVolumeBound_of_pure hp) T

/-- An arbitrary cofinal subfamily with only the component test suffices. -/
theorem baseBig_of_edge_generation {ℱ : Filter ℕ} [ℱ.NeBot] {N : ℕ → W.T.X.Line}
    (hf : ℱ ≤ atTop) (hn : ∀ᶠ d in ℱ, BasePower h W d (N d))
    (hg : EdgeGeneration W.edge (Filter.map N ℱ)) : BaseBig h W := by
  obtain ⟨T,_,ht⟩ := hg.good_near W.snc.isClosed
  have hs : ∀ᶠ d in ℱ, HasEdgeMetric W (T * N d) := eventually_map.mp ht
  obtain ⟨d,⟨hd,he⟩,hp,hb⟩ := ((hn.and hs).and (((eventually_gt_atTop (0:ℕ)).and
    (eventually_big_from_edge h W T)).filter_mono hf)).exists
  exact ⟨d,N d,hp,hd,hb _ hd he⟩

/-- Choose the family from the estimate itself. Only generation near the
boundary along *one* cofinal filter remains to be checked. The resulting
bigness after any fixed subtraction holds along the full tail. -/
theorem baseEstimate_edge_test (he : BaseEstimate h W) :
    ∃ N : ℕ → W.T.X.Line, (∀ d, BasePower h W d (N d)) ∧
      ∀ ℱ : Filter ℕ, ℱ.NeBot → ℱ ≤ atTop → EdgeGeneration W.edge (Filter.map N ℱ) →
        BaseBig h W ∧ ∀ Q : W.T.X.Line, ∀ᶠ d in atTop, Big (N d / Q) := by
  obtain ⟨N,hn,_,ht⟩ := baseFamily h W he
  refine ⟨N,hn,fun ℱ _ hf hg => ?_⟩
  have hb := baseBig_of_edge_generation h W hf (.of_forall hn) hg
  refine ⟨hb,ht.mp ?_⟩
  obtain ⟨d,A,hd,ha,hb'⟩ := hb
  exact ⟨d,hd,hb'.of_isomorphic (BasePower.unique h W ha (hn d))⟩

#print axioms periodForm_slice_lower
#print axioms SmoothMarked.big
#print axioms eventually_big_from_edge
#print axioms baseBig_of_edge_generation
#print axioms baseEstimate_edge_test
end SelectedFrame.GriffithsPatch
end Positive.Active
end
