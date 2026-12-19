import DengGraphDeepChoice

/-! # Deep graph choices without separation for a smooth marking

A positive continuous length in the given degree pulls back on the full
complement. Extend the ratios with regular frames over omitted axes, then
use density to recover the same length and to glue. No unmarked root of
the given power and no growth estimate on the sheet are assumed.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

open Filter Topology

namespace Deng.MetricCocycle
variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt}

private theorem punct_nontrivial (hE : SNC Y.π E) (x : Y.ratPt) : (punct E x).NeBot := by
  have := punctOn_neBot hE.isClosed hE.isCartier isOpen_univ (Set.mem_univ x)
  exact (punctOn_val E x Set.univ).neBot

/-- Remove an omitted axis in a frame quotient. The positive limit of its
norm ensures that the extension is a unit, even at multiple intersections. -/
private theorem remove_ratio (hE : SNC Y.π E) (i : D ⊆ E) (p : Off D)
    {f : Off E → ℂ} (hf : ∀ᶠ q in punct E p.val, HolAt f q)
    {c : ℝ} (hc : 0 < c) (ht : Tendsto (fun q ↦ ‖f q‖) (punct E p.val) (𝓝 c)) :
    ∃ F : Off D → ℂ, HolAt F p ∧ F p ≠ 0 ∧ ∀ᶠ q in punct E p.val, F (forgetOff i q) = f q := by
  have hv := punctOn_val E p.val Set.univ
  have hh : ∀ᶠ q in punctOn E p.val Set.univ, HolAt (fun z : OffOn E Set.univ ↦ f z.val) q :=
    (hv.eventually hf).mono fun _ h ↦ h.comp regAt_subtype_val
  obtain ⟨b,hb,_⟩ := existsUnique_offOn_snc hE isOpen_univ (Set.mem_univ p.val) hh (by
    intro a
    refine ⟨0,c+1,zero_lt_one,by positivity,?_⟩
    filter_upwards [hv.eventually (ht.eventually_lt_const (lt_add_one c))] with q hq
    rw [neg_zero,Real.rpow_zero,mul_one]; exact hq.le)
  have he : ∀ᶠ q in punct E p.val, b.rep q.val = f q := by
    have h : Tendsto (fun q : Off E ↦ (⟨q,trivial⟩ : OffOn E Set.univ)) (punct E p.val)
        (punctOn E p.val Set.univ) := tendsto_comap_iff.mpr tendsto_id
    exact h.eventually hb
  refine ⟨b.rep ∘ Subtype.val,b.holAt_rep.comp regAt_subtype_val,?_,he⟩
  have := punct_nontrivial hE p.val
  have eq : ‖b.rep p.val‖ = c := tendsto_nhds_unique_of_eventuallyEq
    (b.holAt_rep.continuousAt.tendsto.norm.comp (punct_nhds E p.val)) ht
    (he.mono fun _ h ↦ congrArg norm h)
  exact norm_pos_iff.mp (eq.symm ▸ hc : 0 < ‖b.rep p.val‖)

variable {K : HolLine (Off D)} {T : HolLine (Off E)} {w : Off D → ℝ}
    {v : Off E → ℝ} {g : Off E → ℂ}

private theorem lift_at (hE : SNC Y.π E) (i : D ⊆ E) (hw : ∀ p, 0 < w p)
    (hr : RegularWeight K w) (j : FramePull (forgetOff i) K T g)
    (e : ∀ q, w (forgetOff i q) = ‖g q‖ * v q) {t : (HolSheaf (Off E)).Rawˣ}
    (p : Off D) (ht : ∀ᶠ q in punct E p.val, T.RegAt q t)
    {c : ℝ} (hc : 0 < c) (hl : Tendsto (length v t) (punct E p.val) (𝓝 c)) :
    ∃ u : (HolSheaf (Off D)).Rawˣ, K.RegAt p u ∧
      ∀ᶠ q in punct E p.val, g q * vals u.val (forgetOff i q) = vals t.val q := by
  have hi : Tendsto (forgetOff i) (punct E p.val) (𝓝 p) :=
    tendsto_subtype_rng.mpr (punct_nhds E p.val)
  obtain ⟨s,hs⟩ := K.exists_frame p
  obtain ⟨b,hb⟩ := j s
  let f := vals t.val / vals b.val
  have hf : ∀ᶠ q in punct E p.val, HolAt f q := by
    filter_upwards [ht,hi.eventually hs.eventually] with q hq hs'
    exact holAt_ratio hq ((hb q).1 hs')
  have hpos : 0 < length w s p := mul_pos (norm_pos_iff.mpr (vals_ne s p)) (hw p)
  have eq (q : Off E) : length w s (forgetOff i q) = ‖vals b.val q‖ * v q := by
    rw [length,e,(hb q).2,norm_mul]; ring
  have hf' : Tendsto (fun q ↦ ‖f q‖) (punct E p.val) (𝓝 (c / length w s p)) := by
    apply (hl.div ((hr s p hs).tendsto.comp hi) hpos.ne').congr
    intro q
    have hv := right_ne_zero_of_mul ((e q) ▸ (hw (forgetOff i q)).ne' : ‖g q‖ * v q ≠ 0)
    change length v t q / length w s (forgetOff i q) = _
    rw [eq,length,mul_div_mul_right _ _ hv]; exact (norm_div _ _).symm
  obtain ⟨F,hF,hn,hq⟩ := remove_ratio hE i p hf (div_pos hc hpos) hf'
  let u := HolSheaf.germ F * s.val
  have hu : K.RegAt p u := hs.left_mul (HolSheaf.regAt_germ hF)
  have he (z : Off D) (hz : HolAt F z) : vals u z = F z * vals s.val z := by
    rw [show u = HolSheaf.germ F * s.val from rfl,map_mul,Pi.mul_apply,
      show vals _ z = _ from value_holGerm hz]
  have unit (z : Off D) (hz : HolAt F z) (h0 : F z ≠ 0) : IsUnit (u z) :=
    vals_isUnit.mp (by rw [he z hz]; exact mul_ne_zero h0 (vals_ne s z))
  refine ⟨LineBundle.unitize u,hu.unitize (unit p hF hn),?_⟩
  filter_upwards [hq,hi.eventually hF.eventually] with q h h'
  have h0 : F (forgetOff i q) ≠ 0 := h.symm ▸ div_ne_zero (vals_ne t q) (vals_ne b q)
  have ee : vals (LineBundle.unitize u).val (forgetOff i q) = vals u (forgetOff i q) :=
    congrArg (fun z ↦ HolRing.value z) (LineBundle.unitize_apply (unit _ h' h0))
  rw [ee,he _ h',h,mul_left_comm,← (hb q).2]
  exact div_mul_cancel₀ _ (vals_ne b q)

private theorem near_punct {P : Off E → Prop} {p : Off D} (h : ∀ᶠ q in punct E p.val, P q) :
    ∀ᶠ x in 𝓝 p, ∀ᶠ q in punct E x.val, P q := by
  apply continuousAt_subtype_val.tendsto.eventually (p := fun z ↦ ∀ᶠ q in punct E z, P q)
  simp only [punct,away,eventually_comap] at h ⊢
  exact eventually_nhds_nhdsWithin.mpr h

private theorem val_unique (hE : SNC Y.π E) (i : D ⊆ E) {p : Off D}
    {s u : (HolSheaf (Off D)).Rawˣ} (hs : K.RegAt p s) (hu : K.RegAt p u)
    (he : ∀ᶠ q in punct E p.val, vals s.val (forgetOff i q) = vals u.val (forgetOff i q)) :
    vals s.val p = vals u.val p := by
  have := punct_nontrivial hE p.val
  have hi : Tendsto (forgetOff i) (punct E p.val) (𝓝 p) :=
    tendsto_subtype_rng.mpr (punct_nhds E p.val)
  apply (div_eq_one_iff_eq (vals_ne u p)).mp
  apply tendsto_nhds_unique_of_eventuallyEq
    ((holAt_ratio hs hu).continuousAt.tendsto.comp hi) tendsto_const_nhds
  filter_upwards [he] with q hq
  exact (div_eq_one_iff_eq (vals_ne u _)).mpr hq

/-- On the complement of the selected divisor, the punctured regular frame
extends uniquely across omitted components. Its length is unchanged. -/
private theorem lift_frame (hE : SNC Y.π E) (i : D ⊆ E) (hw : ∀ p, 0 < w p)
    (hr : RegularWeight K w) (j : FramePull (forgetOff i) K T g)
    (e : ∀ q, w (forgetOff i q) = ‖g q‖ * v q) {t : (HolSheaf (Off E)).Rawˣ}
    (ho : IsOpen U) (ht : ∀ q : Off E, q.val ∈ U → T.RegAt q t)
    {a : Y.ratPt → ℝ} (ha : ∀ x ∈ U, 0 < a x ∧ ContinuousAt a x)
    (hl : ∀ q : Off E, q.val ∈ U → length v t q = a q.val) :
    ∃ u : (HolSheaf (Off D)).Rawˣ, ∀ p : Off D, p.val ∈ U → K.RegAt p u ∧ length w u p = a p.val := by
  have h (p : Off D) : ∃ s : (HolSheaf (Off D)).Rawˣ, p.val ∈ U → K.RegAt p s ∧
      ∀ᶠ q in punct E p.val, g q * vals s.val (forgetOff i q) = vals t.val q := by
    by_cases hp : p.val ∈ U
    · have hm := punct_mem E (ho.mem_nhds hp)
      obtain ⟨u,hu⟩ := lift_at hE i hw hr j e p (hm.mono ht) (ha _ hp).1
        (((ha _ hp).2.tendsto.comp (punct_nhds E p.val)).congr' (hm.mono fun q hq ↦ (hl q hq).symm))
      exact ⟨u,fun _ ↦ hu⟩
    · exact ⟨1,fun h ↦ (hp h).elim⟩
  choose s hs using h
  let b : (HolSheaf (Off D)).Raw := fun p ↦ (s p).val p
  let u := LineBundle.unitize b
  have eu (p : Off D) : u.val p = (s p).val p :=
    LineBundle.unitize_apply (vals_isUnit.mp (vals_ne (s p) p))
  have ng (q : Off E) : g q ≠ 0 := norm_ne_zero_iff.mp (left_ne_zero_of_mul
    (by rw [← e q]; exact (hw _).ne'))
  refine ⟨u,fun p hp ↦ ⟨(hs p hp).1.congr ?_,?_⟩⟩
  · filter_upwards [(ho.preimage continuous_subtype_val).eventually_mem hp,
      (hs p hp).1.eventually,near_punct (hs p hp).2] with q hq hq' he
    refine (unique_vals hq' (hs q hq).1 ?_).trans (eu q).symm
    filter_upwards [hq'.eventually,(hs q hq).1.eventually,near_punct he,
      near_punct (hs q hq).2] with x hx hx' h₁ h₂
    apply val_unique hE i hx hx'
    filter_upwards [h₁,h₂] with z hz hz' using mul_left_cancel₀ (ng z) (hz.trans hz'.symm)
  · have he : vals u.val p = vals (s p).val p := congrArg (fun z ↦ HolRing.value z) (eu p)
    rw [length,he]
    have := punct_nontrivial hE p.val
    have hi : Tendsto (forgetOff i) (punct E p.val) (𝓝 p) :=
      tendsto_subtype_rng.mpr (punct_nhds E p.val)
    apply tendsto_nhds_unique_of_eventuallyEq ((hr _ p (hs p hp).1).tendsto.comp hi)
      ((ha p.val hp).2.tendsto.comp (punct_nhds E p.val))
    filter_upwards [(hs p hp).2,punct_mem E (ho.mem_nhds hp)] with q hq hq'
    change ‖vals (s p).val (forgetOff i q)‖ * w (forgetOff i q) = a q.val
    rw [← hl q hq',length,← hq,norm_mul,e]; ring

private theorem adapted_of_positive (hd : IsClosed D) {l : Off D → ℝ} (ho : IsOpen U)
    {a : Y.ratPt → ℝ} (ha : ∀ x ∈ U, 0 < a x ∧ ContinuousAt a x)
    (hl : ∀ p : Off D, p.val ∈ U → l p = a p.val) : Adapted D U l := by
  intro y hy hdy b
  have hc := (ha y hy).1
  have ht : Tendsto l (punct D y) (𝓝 (a y)) :=
    ((ha y hy).2.tendsto.comp (punct_nhds D y)).congr'
      ((punct_mem D (ho.mem_nhds hy)).mono fun p hp ↦ (hl p hp).symm)
  constructor
  · intro ε hε
    have hr := b.holAt_evalFn.continuousAt.tendsto.norm.comp (punct_nhds D y)
    rw [b.evalFn_zero hd hdy,norm_zero] at hr
    refine ⟨a y+1,by positivity,?_⟩
    filter_upwards [ht.eventually_lt_const (lt_add_one _),hr.eventually_lt_const zero_lt_one,
      (punct_val _ _).eventually (b.pos hd)] with p hp hr' hp'
    have h1 := Real.rpow_le_rpow_of_exponent_ge hp' hr'.le (neg_nonpos.mpr hε.le)
    rw [Real.rpow_zero] at h1
    exact hp.le.trans (le_mul_of_one_le_right (by positivity) h1)
  · refine ⟨0,(a y)⁻¹+1,zero_lt_one,by positivity,?_⟩
    filter_upwards [(ht.inv₀ hc.ne').eventually_lt_const (lt_add_one _)] with p hp
    rw [neg_zero,Real.rpow_zero,mul_one]; exact hp.le

end Deng.MetricCocycle

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)

variable {d : ℕ} {A : W.T.X.Line} {η : Form W.T.ratPt}

/-- Keep the positive continuous length on a whole neighbourhood, not just
its two subpower bounds. This uses the original marking in degree d. -/
private theorem smooth_base_frame (hs : SmoothMarked h W d A η) (x : W.T.ratPt) :
    ∃ (U : Set W.T.ratPt) (v : (HolSheaf (Off W.edge)).Rawˣ) (a : W.T.ratPt → ℝ),
      IsOpen U ∧ x ∈ U ∧ (∀ z ∈ U, 0 < a z ∧ ContinuousAt a z) ∧
      ∀ p : Off W.edge, p.val ∈ U → ((baseCocycle h W).line ^ d).RegAt p v ∧
        MetricCocycle.length (baseWeight h W ^ d) v p = a p.val := by
  obtain ⟨g,φ,hg,hm,hw⟩ := hs
  obtain ⟨V,u,v,ho,hx,hu,hv,-⟩ := hg x
  obtain ⟨U,ξ,hx',_,he,_⟩ := hm x _ ⟨u,hu x hx,rfl⟩
  let a (z : W.T.ratPt) := Real.sqrt (Real.exp (-(ξ.value z).re))
  refine ⟨V ∩ U,v,a,ho.inter U.isOpen,⟨hx,hx'⟩,fun z hz ↦ ⟨Real.sqrt_pos.mpr (Real.exp_pos _),?_⟩,
    fun p hp ↦ ⟨(hv p hp.1).1,?_⟩⟩
  · exact (Complex.continuous_re.continuousAt.comp
      (ξ.smoothOn_value hz.2).continuousAt).neg.rexp.sqrt
  · let l := MetricCocycle.length (baseWeight h W ^ d) v
    have eq : -(ξ.value p.val).re = Real.log (l p ^ 2) := by
      rw [he p.val hp.2,Complex.ofReal_re,hw p]
      dsimp only [l,MetricCocycle.length,Pi.pow_apply]
      have hg' := norm_pos_iff.mpr (hg.ne p)
      have hu' := norm_pos_iff.mpr (vals_ne u p.val)
      have hw' := baseWeight_pos h W p
      rw [(hv p hp.1).2,norm_mul,mul_right_comm,mul_pow (‖g p‖ * _),
        Real.log_mul (by positivity) (by positivity)]
      ring
    have hpos : 0 < l p := mul_pos (norm_pos_iff.mpr (vals_ne v p)) (pow_pos (baseWeight_pos h W p) d)
    unfold a
    rw [eq,Real.exp_log (pow_pos hpos 2),Real.sqrt_sq hpos.le]

section Sheet
variable {Y : SchFT ℂ} {π : Y ⟶ P.O} {m : ℕ}
    (B : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "Δ" => B.boundary.divisor
local notation "E₁" => B.μ.hom ⁻¹' W.edge
local notation "ι₁" => forgetOff (Y := B.Z) (E := E₁) B.boundary.subset
local notation "v₁" => r.resolvedWeight h W B

/-- On any resolved sheet the degree-d Griffiths line has regular frames
with strictly positive continuous lengths across the selected boundary.
The omitted components need not be disjoint from that boundary. -/
theorem smooth_sheet_frame (hs : SmoothMarked h W d A η) (y : B.Z.ratPt) :
    ∃ (U : Set B.Z.ratPt) (u : (HolSheaf (Off Δ)).Rawˣ) (a : B.Z.ratPt → ℝ),
      IsOpen U ∧ y ∈ U ∧ (∀ z ∈ U, 0 < a z ∧ ContinuousAt a z) ∧
      ∀ p : Off Δ, p.val ∈ U → (r.griffithsLine h B ^ d).RegAt p u ∧
        MetricCocycle.length ((v₁) ^ d) u p = a p.val := by
  obtain ⟨V,s,a,ho,hy,ha,hs'⟩ := smooth_base_frame h W hs (B.μ.pt y)
  obtain ⟨t,ht⟩ := B.base_frames ((baseCocycle h W).line ^ d) s
  obtain ⟨g,hg⟩ := r.compare_powers h W B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B)
  have hj := B.selected_frames (hg d).1
  have eq (p : Off (E₁)) : ((v₁) ^ d) ((ι₁) p) =
      ‖vals (g ^ d).val (B.sheetInv p)‖ * (baseWeight h W ^ d) (restrictMap B.μ W.edge p) := by
    have e := (hg d).2 (B.sheetInv p)
    rw [B.sheetInv_base,show B.activeOpen (B.sheetInv p) = (ι₁) p from
      Subtype.ext (B.sheetInv_active p)] at e
    exact e
  have hv (p : Off Δ) := pow_pos (r.resolvedWeight_pos h W B p) d
  have hr := r.griffiths_regularWeight h B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B) d
  let U := B.μ.pt ⁻¹' V
  have hU : IsOpen U := ho.preimage (B.μ.continuous_pt _)
  have hb (z : B.Z.ratPt) (hz : z ∈ U) : 0 < (a ∘ B.μ.pt) z ∧ ContinuousAt (a ∘ B.μ.pt) z :=
    ⟨(ha _ hz).1,(ha _ hz).2.comp (B.μ.continuous_pt _).continuousAt⟩
  obtain ⟨u,hu⟩ := lift_frame B.full_snc B.boundary.subset hv hr hj
    (v := (baseWeight h W ^ d) ∘ restrictMap B.μ W.edge) eq (t := t) hU
    (fun q hq ↦ (ht q).1 (hs' (restrictMap B.μ W.edge q) hq).1) hb (by
      intro q hq
      simp only [MetricCocycle.length,Function.comp_apply,(ht q).2,Pi.one_apply,one_mul]
      exact (hs' (restrictMap B.μ W.edge q) hq).2)
  exact ⟨U,u,_,hU,hy,hb,hu⟩

/-- A smooth marking of the first power yields the literal log gauge of
the unpowered line on the sheet, with all exponents equal to zero. -/
theorem griffithsLogGauge_smooth_one (hs : SmoothMarked h W 1 A η) :
    r.griffithsLogGauge h B := by
  intro y _
  obtain ⟨U,u,a,ho,hy,ha,hu⟩ := r.smooth_sheet_frame h W B hs y
  simp only [pow_one] at hu
  let C := r.griffithsCocycle h B
  let c := fun i ↦ vals u.val / vals (C.frame i).val
  obtain ⟨b⟩ := equation_exists B.active_snc.isCartier y
  have hpos := (ha y hy).1
  have ht := (ha y hy).2.tendsto.comp (punct_nhds Δ y)
  refine ⟨b,1,fun p _ ↦ b.evalFn p,c,fun p ↦ a p.val,0,0,0,a y+1,(a y)⁻¹+1,
    regAt_pi.mpr (fun _ ↦ b.holAt_evalFn),fun p ↦ by simp,by positivity,by positivity,?_⟩
  filter_upwards [punct_mem Δ (ho.mem_nhds hy),ht.eventually_lt_const (lt_add_one _),
    (ht.inv₀ hpos.ne').eventually_lt_const (lt_add_one _)] with p hp ht' ht''
  refine ⟨fun i hi ↦ ⟨holAt_ratio (hu p hp).1 (C.regular hi),div_ne_zero (vals_ne _ _) (vals_ne _ _),?_⟩,
    fun i j hi hj ↦ ?_,?_,?_⟩
  · have he := r.resolvedWeight_sq h W B i p hi
    have hne : 0 < MetricCocycle.length (v₁) (C.frame i) p :=
      mul_pos (norm_pos_iff.mpr (vals_ne _ _)) (r.resolvedWeight_pos h W B p)
    rw [he,Real.sqrt_sq hne.le,← (hu p hp).2]
    change ‖vals u.val p‖ * (v₁) p = ‖vals u.val p / vals (C.frame i).val p‖ *
      (‖vals (C.frame i).val p‖ * (v₁) p)
    rw [norm_div,← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (vals_ne _ _))]
  · simp only [c,Pi.div_apply,C.transition hi hj,mul_comm (C.factor i j p),← div_div]
    exact div_mul_cancel₀ _ (C.ne i j p hi hj)
  · simpa [logFrameSize] using ht'.le
  · simpa [logFrameSize] using ht''.le

/-- The actual pullback of the marked line works in every multiple. No
separation, logarithmic gauge, or evenness is used to identify the line. -/
theorem markedTop_smooth_on_sheet (hs : SmoothMarked h W d A η) (k : ℕ) :
    r.MarkedTop h W B (d*k) (B.μ.hom.lineMap (A^k)) := by
  let n := d*k
  have ha := (hs.balanced h W).balanced_pow h W k
  obtain ⟨_,hf⟩ := ha
  obtain ⟨g,hg⟩ := r.compare_powers h W B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B)
  have hp := hf.pull_balanced W.snc B.μ (B.base_frames _)
  have hj := B.selected_frames (hg n).1
  have eq (p : Off (E₁)) : ((v₁) ^ n) ((ι₁) p) =
      ‖vals (g ^ n).val (B.sheetInv p)‖ * (baseWeight h W ^ n) (restrictMap B.μ W.edge p) := by
    have e := (hg n).2 (B.sheetInv p)
    rw [B.sheetInv_base,show B.activeOpen (B.sheetInv p) = (ι₁) p from
      Subtype.ext (B.sheetInv_active p)] at e
    exact e
  have hv (p : Off Δ) := pow_pos (r.resolvedWeight_pos h W B p) n
  obtain ⟨N,hN⟩ : ∃ N, r.MarkedTop h W B n N := by
    apply MetricCocycle.prolong B.active_snc _ hv
    intro y _
    obtain ⟨U,u,a,ho,hy,ha',hu⟩ := r.smooth_sheet_frame h W B hs y
    refine ⟨U,u^k,ho,hy,fun p hp' ↦ ?_,?_⟩
    · rw [show n = d*k from rfl,pow_mul,Units.val_pow_eq_pow_val]
      exact (hu p hp').1.pow k
    · apply adapted_of_positive B.active_snc.isClosed ho (a := fun z ↦ a z ^ k)
        (fun z hz ↦ ⟨pow_pos (ha' z hz).1 _,(ha' z hz).2.pow k⟩)
      intro p hp'
      rw [← (hu p hp').2,MetricCocycle.length,MetricCocycle.length,Units.val_pow_eq_pow_val,
        map_pow,Pi.pow_apply,norm_pow,Pi.pow_apply,mul_pow]
      exact congrArg (fun z ↦ ‖vals u.val p‖ ^ k * z) (pow_mul ((v₁) p) d k)
  obtain ⟨u,hu⟩ := hN
  have hc := r.griffiths_regularWeight h B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B) n
  have hn := hu.enlarge B.boundary.subset B.full_snc B.active_snc hv hc
    (s := (baseWeight h W ^ n) ∘ restrictMap B.μ W.edge) hj eq
  have hi := Prolongs.unique B.full_snc
    (fun p ↦ pow_pos (baseWeight_pos h W (restrictMap B.μ W.edge p)) n) ⟨_,hn⟩ hp
  exact Prolongs.change_line ⟨u,hu⟩ hi

/-- Graded frames on the prescribed numerator, including when selected and
omitted components meet. -/
theorem gradeFrames_smooth_on_sheet (hs : SmoothMarked h W d A η) (k : ℕ) (he : Even (d*k)) :
    r.GradeWeightFrames h W B (d*k) (B.μ.hom.lineMap (A^k)) :=
  r.gradeReading_of_markedTop h W B (r.markedTop_smooth_on_sheet h W B hs k) he

end Sheet

/-- The deep choice in arbitrary dimension, with no GraphBoundary premise.
We keep the very sheet supplied by graphDeep_smooth and its two big twists. -/
theorem graphDeep_smooth_unconditional (hs : SmoothMarked h W d A η) (hd : 0 < d)
    (k : ℕ) (hk : 0 < k) (he : Even (d*k)) (start : FiniteImage (F.C.loopGroup r.b)) :
    ∃ T : r.Twisted W (A^k) (r.graphTensorWeight h (d*k)),
      r.GraphDeepChoice h W (d*k) start T := by
  obtain ⟨T,Q,_⟩ := (r.graphDeep_smooth h W hs hd).2.2 k hk he start
  exact ⟨T,Q,r.gradeFrames_smooth_on_sheet h W T.B hs k he⟩

#print axioms smooth_sheet_frame
#print axioms griffithsLogGauge_smooth_one
#print axioms markedTop_smooth_on_sheet
#print axioms gradeFrames_smooth_on_sheet
#print axioms graphDeep_smooth_unconditional

end SelectedFrame.Restriction
end Positive.Active
end
