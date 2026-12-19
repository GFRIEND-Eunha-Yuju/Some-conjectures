import GenusTerminalCone40
import GenusDetMetric40

/-! # The terminal margin away from a moving Cartier exceptional set

The maximum argument of `GenusTerminal40` only needs an equation and a
nonempty complement. In particular the extra divisor cutting out the drop of
rank need not have normal crossings. The estimates below concern the original
ambient space, not a curve or a modification of it.

The matched window gives nonnegative traces and an unconditional second
mixed lower bound. For the graph-tensor slope, no match is presumed: a
failed start gives a finite negative test or two-sided bounds for the loss.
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
open Analytic.Form SmoothMetric Scheme.IdealSheafData SelectedFrame.GriffithsPatch
open private edge_data edgeUnit good_frame frame_product from DengSatSingular
open private trace_nonneg from DengBaseBigDim
open private relative_continuous from DengVolumeBridge
attribute [local instance] IsProjective.isProper
variable {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]
  {D : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ} {s : ℕ}

open TopologicalSpace
open private primitive_control from GenusTerminalCone40

omit [Smooth Z.π] [IsIntegral Z.X] in
/-- Zero extension over a closed set. No smoothness along the set is used. -/
private theorem cartier_max (hd : IsClosed D) (hne : Dᶜ.Nonempty)
    {r : Off D → ℝ} (hc : Continuous r) (hp : ∀ p, 0 < r p)
    (hz : ∀ y : Z.ratPt, y.val.support ∈ D → Tendsto r (punct D y) (𝓝 0)) :
    ∃ p, ∀ q, r q ≤ r p := by
  classical
  let R := fun y : Z.ratPt => if h : y.val.support ∉ D then r ⟨y,h⟩ else 0
  have hr (q : Off D) : R q.val = r q := dite_eq_left q.property
  have h : Continuous R := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y.val.support ∈ D
    · have e : R y = 0 := dite_eq_right (not_not.mpr hy)
      rw [ContinuousAt,e]
      intro U hu
      have h := hz y hy hu
      rw [mem_map,punct,Deng.away,mem_comap] at h
      obtain ⟨V,hV,he⟩ := h
      change ∀ᶠ z in 𝓝 y, R z ∈ U
      filter_upwards [eventually_nhdsWithin_iff.mp (show ∀ᶠ z in Deng.away D y, z ∈ V from hV)] with z hz
      by_cases h : z.val.support ∉ D
      · rw [show R z = _ from hr ⟨z,h⟩]; exact he (show (⟨z,h⟩ : Off D).val ∈ V from hz h)
      · rw [show R z = 0 from dite_eq_right h]; exact mem_of_mem_nhds hu
    · have ho : IsOpen {p : Z.ratPt | p.val.support ∉ D} :=
        hd.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
      exact (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (g := R) (x := ⟨y,hy⟩)).mp
        (show ContinuousAt (R ∘ Subtype.val : Off D → ℝ) _ by rw [show (R ∘ Subtype.val : Off D → ℝ) = r from funext hr]; exact hc.continuousAt)
  obtain ⟨z,hz⟩ := SFT.exists_ratPt_mem (X := Z) hne hd.isOpen_compl.isLocallyClosed
  let q : Off D := ⟨z,hz⟩
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨q.val,trivial⟩ h.continuousOn
  have hpos := (hp q).trans_le ((hr q).symm.le.trans (hy (Set.mem_univ _)))
  by_cases hd : y.val.support ∉ D
  · exact ⟨⟨y,hd⟩,fun p => (hr p).symm.le.trans ((hy (Set.mem_univ _)).trans (hr ⟨y,hd⟩).le)⟩
  · exact False.elim (hpos.ne' (dite_eq_right hd))

omit [IsIntegral Z.X] in
/-- A one-sided weight gives a contact point for every smooth reference metric. -/
private theorem cartier_contact (hd : IsClosed D) (hcart : (boundaryIdeal D).IsCartier)
    (hne : Dᶜ.Nonempty)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) {n : ℕ} (hn : 0 < n)
    (τ : KForm Z.ratPt) {η : Form Z.ratPt}
    (hm : (frames (Z.holLine cxPt (boundaryLine D) * Z.holLine cxPt A ^ n)).HasMetric η) :
    ∃ y, 0 ≤ ((τ.Λ η).value y).re := by
  obtain ⟨ψ,hψ⟩ := hm
  obtain ⟨ht,hb⟩ := edge_data hd hcart
  let t := vals (edgeUnit D).val
  let ρ := fun z ↦ lns (t z) + (n : ℝ) * φ z
  let r := fun p : Off D ↦ Real.exp (ρ p.val - ψ p.val)
  have hc : Continuous r := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := relative_continuous hψ ((hi p.val p.property).twist (ht _ p.property) n)
    exact ((h.neg.congr (g := fun z ↦ ρ z - ψ z) (.of_forall fun z ↦ neg_sub _ _)).rexp).comp
      continuous_subtype_val.continuousAt
  have hz (y : Z.ratPt) (hy : y.val.support ∈ D) : Tendsto r (punct D y) (𝓝 0) := by
    obtain ⟨f,a,hf,ha⟩ := hs y hy
    obtain ⟨b,g,hg,he⟩ := hb y
    have hr := b.holAt_evalFn.continuousAt.tendsto.norm
    rw [b.evalFn_zero hd hy,norm_zero] at hr
    have hslow := (Slow.equation_iff_of_tendsto (tendsto_id (x := away D y)) hd a b _).mp ha
    have hflat := good_frame (frame_product hg hf n)
    have hl := pole_of_slow hf hg (hr.mono_left nhdsWithin_le_nhds) (b.pos hd) he hslow hn hflat
    have hlim := hl.atBot_add ((relative_continuous hψ hflat).neg.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z : Z.ratPt | z.val.support ∉ D})))
    have hp : Tendsto (fun z ↦ ρ z - ψ z) (away D y) atBot := by
      apply hlim.congr'; filter_upwards with z; dsimp [ρ,t]; ring
    exact (Real.tendsto_exp_atBot.comp hp).comp tendsto_comap
  obtain ⟨p,hp⟩ := cartier_max hd hne hc (fun _ ↦ Real.exp_pos _) hz
  obtain ⟨m,e,hy⟩ := CManifold.exists_dim p.val
  let z := e p.val
  have he : z ∈ e.target := e.map_source hy
  have ep : e.symm z = p.val := e.left_inv hy
  have hoff : (e.symm z).val.support ∉ D := ep.symm ▸ p.property
  refine ⟨e.symm z,trace_nonneg τ he (fun v ↦ ?_)⟩
  let L := frames (Z.holLine cxPt (boundaryLine D) * Z.holLine cxPt A ^ n)
  obtain ⟨f,hf⟩ := L.cover (e.symm z)
  obtain ⟨U,u,hu,du,eu,eq⟩ := hψ _ f hf
  have ht' : Tests U e.symm z := ⟨(e.symm_regAt he).smoothAt,hu⟩
  let a := fun w ↦ (u.value (e.symm w)).re
  have hv : u.value ∘ e.symm =ᶠ[𝓝 z] fun w ↦ (a w : ℂ) := by
    filter_upwards [ht'.eventually] with w hw
    simp only [a,Function.comp_apply,eu _ hw.mem,Complex.ofReal_re]
  have ha : ContDiffAt ℝ ∞ (u.value ∘ e.symm) z :=
    ((u.smoothOn_value hu).comp ht'.smoothAt).contDiffAt
  rw [← eval_restr (β := η) (le := le_top) ht', ← eq, eval_ddbar du he hu,chernEval_congr hv]
  apply chern_contact (f := a) ((Complex.reCLM.contDiff.contDiffAt.comp _ ha).of_le (by simp))
  let γ := fun t : ℂ ↦ z + t • v
  have hγ : HolAt γ 0 := holAt_iff.mpr (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have h₀ : γ 0 = z := by simp [γ]
  have hγ' : HolAt e.symm (γ 0) := h₀.symm ▸ e.symm_regAt he
  have hρ : Good L ρ (e.symm z) := (hi _ hoff).twist (ht _ hoff) n
  have hc' := (hρ f hf).2 _ (hγ'.comp hγ) (congrArg e.symm h₀)
  have ho : IsOpen {q : Z.ratPt | q.val.support ∉ D} := hd.isOpen_compl.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have htend : Tendsto (e.symm ∘ γ) (𝓝 0) (𝓝 (e.symm z)) := by
    simpa only [Function.comp_apply,h₀] using (hγ'.comp hγ).continuousAt.tendsto
  apply (hc'.add (Contact.const (ψ p.val - ρ p.val))).mono
  · change ρ (e.symm (γ 0)) - lns (f (e.symm (γ 0))) + _ = (u.value (e.symm (γ 0))).re
    rw [h₀,eu _ hu,Complex.ofReal_re,ep]; unfold lns; ring
  · filter_upwards [htend.eventually (ho.eventually_mem hoff),htend.eventually (U.isOpen.eventually_mem hu)] with w hw hw'
    have hle : ρ (e.symm (γ w)) - ψ (e.symm (γ w)) ≤ ρ p.val - ψ p.val := Real.exp_le_exp.mp (hp ⟨_,hw⟩)
    change ρ (e.symm (γ w)) - lns (f (e.symm (γ w))) + _ ≤ (u.value (e.symm (γ w))).re
    rw [eu (e.symm (γ w)) hw',Complex.ofReal_re]; unfold lns; linarith

/-- The one-sided estimate alone controls every harmonic trace. -/
theorem SlowAtEdge.trace_of_cartier (hs : SlowAtEdge D A φ)
    (hd : IsClosed D) (hcart : (boundaryIdeal D).IsCartier)
    (hne : Dᶜ.Nonempty)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hdim : PureDim Z.ratPt s) (τ : KForm Z.ratPt) (x : Z.ratPt) {ξ : Form Z.ratPt}
    (hm : (frames (Z.holLine cxPt A)).HasMetric ξ) : 0 ≤ traceDegree τ x ξ := by
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  obtain ⟨δ,_,hδ⟩ := (frames (Z.holLine cxPt (boundaryLine D))).metric
  by_contra! hneg
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (traceDegree τ x δ / -traceDegree τ x ξ)))).exists
  have h := metric_mul hδ (metric_pow hm n)
  obtain ⟨y,hy⟩ := cartier_contact hd hcart hne hi hs hn τ (hasMetric_projection τ h)
  rw [← traceDegree_eq hdim τ x y h.choose_spec.curvature] at hy
  have he : traceDegree τ x (δ + (n : ℂ) • ξ) = traceDegree τ x δ + n * traceDegree τ x ξ := by
    simp only [traceDegree,map_add,map_smul,value_add,value_smul,Complex.add_re,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  rw [he] at hy
  linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hb]

open GramTransition GramImage GramImage.OpenRank BlockRead TorsionDet

/-- No positivity on any stratum of the exceptional divisor and no rank
bound there. A codimension estimate on the *closure* of the bad locus
suffices to move that locus into a proper Cartier set. -/
theorem trace_of_rank_excision {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
    {N : ModSh.{0,0,0} Z.X.𝒪} (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)
    (S : N.Sub) (r : ℕ) (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hc : ∀ z ∈ rankBad u J S r, 1 < Order.coheight z)
    (hw : ∀ F : Set Z.X, D ⊆ F → IsClosed F → (boundaryIdeal F).IsCartier →
      (∀ p : Off D, p.val.val.support ∉ F → r ≤ finrank ℂ (fibreSpan u J S p)) →
      (∀ y : Z.ratPt, y.val.support ∉ F → Good (frames (Z.holLine cxPt A)) φ y) ∧
      SlowAtEdge F A φ)
    (τ : KForm Z.ratPt) (x : Z.ratPt) {ξ : Form Z.ratPt}
    (hm : (frames (Z.holLine cxPt A)).HasMetric ξ) : 0 ≤ traceDegree τ x ξ := by
  let z := genericPoint Z.X
  have hz : z ∈ Dᶜ := (genericPoint_spec Z.X).mem_open_set_iff hd.isClosed.isOpen_compl |>.mpr
    (by rw [Set.univ_inter]; exact hd.dense_compl.nonempty)
  have h0 : Order.coheight z = 0 := Order.coheight_eq_zero.mpr
    (fun y _ ↦ Scheme.le_iff_specializes.mpr (genericPoint_specializes y))
  have hgood : z ∉ D ∪ rankBad u J S r := by
    intro h
    have ht := hc z (h.resolve_left hz)
    rw [h0] at ht
    exact (not_lt_of_ge zero_le_one) ht
  obtain ⟨F,hF,hC,hi,hne,hr⟩ := exists_rank_boundary_at u J S r hd.isClosed hgood
  obtain ⟨hg,hs⟩ := hw F (fun _ h ↦ hi (Or.inl h)) hF hC hr
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := Z.ratPt))).mpr cdim_eventually
  have hp : PureDim Z.ratPt (cdim x) := fun y ↦ hasDim_iff.mpr (loc.apply_eq_of_preconnectedSpace y x)
  exact hs.trace_of_cartier hF hC ⟨z,hne⟩ hg hp τ x hm

section Margin
variable {Q H : Z.X.Line}

/-- Spend a full fraction of the twist and use *all* the positive mean
rather than replacing the sum by half a twist. In particular the admissible
loss grows quadratically with the shifted mean. Uniform in S and R. -/
theorem shifted_mixed_margin (hQ : Big Q) (τ : KForm Z.ratPt)
    (hH : (frames (Z.holLine cxPt H)).HasMetric τ.form) (x : Z.ratPt) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (S : Z.X.Line) (R : ℕ), 0 < R →
      ∀ ξ : Form Z.ratPt, (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ →
        let t := (R : ℝ) / k + traceDegree τ x ξ / (cdim x : ℝ)
        0 < t → mixedLoss τ (cdim x - 2) ξ < c * t^2 →
        ∃ d : ℕ, 0 < d ∧ Eff (Q ^ (R*d-1) / S^d) := by
  obtain ⟨k,hk,r,hr,hgap⟩ := residual_shift_gap hQ τ hH
  obtain ⟨a,ha,hprim⟩ := primitive_control τ x
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  refine ⟨k,hk,a*r,mul_pos ha hr,fun S R hR ξ hm ↦ ?_⟩
  dsimp only
  intro ht hsmall
  have hb : Big (Q ^ R / S) := by
    by_contra hn
    let u := traceDegree τ x ξ / (cdim x : ℝ)
    have h := hgap S R hn ξ hm u ht
    change r * ((R : ℝ) / k + u)^2 ≤
      (τ.metric (primitivePart τ x ξ) (primitivePart τ x ξ)).re at h
    rcases hprim ξ hm.choose_spec.curvature with hz | he
    · simp only [hz,map_zero,Complex.zero_re] at h
      exact (not_le_of_gt (mul_pos hr (pow_pos ht 2))) h
    apply hsmall.not_ge
    rw [← he,mul_assoc]
    exact mul_le_mul_of_nonneg_left h ha.le
  obtain ⟨d,hd,he⟩ := hb.exists_eff_div Q
  refine ⟨d,hd,?_⟩
  have hp := Nat.mul_pos hR hd
  rw [div_pow,← pow_mul,div_right_comm] at he
  rwa [show R*d = (R*d-1)+1 from (Nat.sub_add_cancel hp).symm,pow_succ,mul_div_cancel_right] at he
end Margin

open scoped ComplexOrder
open private volume_pos mixed_first from DengBaseBigDim
open private projection_curve from DengBigMetric

/-- A finite-polarization variant. The finite set and both constants are
fixed before the determinant, its rank, or its metric. In particular the
loss is separated from zero in units of the *sum* of rank and trace. -/
theorem residual_finite_mixed_margin {Q : Z.X.Line} (hQ : Big Q)
    (κ : KForm Z.ratPt) (x : Z.ratPt) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ F : Finset (KForm Z.ratPt),
      ∀ (S : Z.X.Line) (R : ℕ), 0 < R → ¬ Big (Q ^ R / S) →
      ∀ ξ : Form Z.ratPt, (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ →
        (∀ σ ∈ F, -(a * R) ≤ traceDegree σ x ξ) →
        2 ≤ cdim x ∧ a * R < traceDegree κ x ξ ∧
          b * ((R : ℝ) + traceDegree κ x ξ)^2 < mixedLoss κ (cdim x - 2) ξ := by
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := Z.ratPt))).mpr cdim_eventually
  have hp : PureDim Z.ratPt (cdim x) := fun y ↦ hasDim_iff.mpr (loc.apply_eq_of_preconnectedSpace y x)
  obtain ⟨a,ha,F,hF⟩ := residual_finite_trace_gap hQ κ x
  have step (S : Z.X.Line) (R : ℕ) (hR : 0 < R) (hn : ¬ Big (Q ^ R / S))
      (ξ : Form Z.ratPt) (hm : (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ)
      (h : ∀ σ ∈ F, -(a * R) ≤ traceDegree σ x ξ) :
      a * R < traceDegree κ x ξ ∧ ¬ Semipositive (κ.P ξ) := by
    refine ⟨(hF S R hR hn ξ hm).resolve_right ?_, ?_⟩
    · rintro ⟨σ,hσ,ht⟩; exact ht.not_ge (h σ hσ)
    · intro hs
      have hap := approximable_of_semipositive Z cxPt (hasMetric_projection κ hm) hs
      exact hn (by simpa only [pow_one,div_eq_mul_inv] using hap.big_mul_pow (hQ.pow hR) 1)
  by_cases hx : 2 ≤ cdim x
  · let s := cdim x - 2
    have hs : cdim x = s+2 := (Nat.sub_add_cancel hx).symm
    rw [hs] at hp
    obtain ⟨δ,hδ,_,he⟩ := strict_mixed_test hp κ x
    let V := (manifoldIntegral (κ.form ^ (s+2))).re
    have hv : 0 < V := volume_pos hp κ x
    have hx' : 0 < (cdim x : ℝ) := Nat.cast_pos.mpr (by omega)
    let w := a / (a+1) / (cdim x : ℝ) * V
    have hw : 0 < w := by unfold w; positivity
    refine ⟨a,δ * w^2,ha,by positivity,F,fun S R hR hn ξ hm h ↦ ?_⟩
    obtain ⟨ht,hns⟩ := step S R hR hn ξ hm h
    have ht' := (mul_pos ha (Nat.cast_pos.mpr hR)).trans ht
    refine ⟨hx,ht,?_⟩
    have hnstr : ¬ Strict (κ.P ξ) := fun h ↦ hns fun _ e z hz v hv ↦ (posCone_of (h e z hz) v hv).le
    have hle := le_of_not_gt (mt (he ξ hm.choose_spec.curvature ht') hnstr)
    let I := (manifoldIntegral (κ.form ^ (s+1) * ξ)).re
    have hI : w * ((R : ℝ) + traceDegree κ x ξ) < I := by
      rw [show I = traceDegree κ x ξ / (cdim x : ℝ) * V from
        mixed_first (s := s+1) hp κ x hm.choose_spec.curvature]
      rw [show w * ((R : ℝ) + traceDegree κ x ξ) =
        (a * ((R : ℝ) + traceDegree κ x ξ) / (a+1)) / (cdim x : ℝ) * V by unfold w; ring]
      apply mul_lt_mul_of_pos_right _ hv
      apply div_lt_div_of_pos_right _ hx'
      rw [div_lt_iff₀ (by positivity : 0 < a+1)]
      linarith only [ht]
    calc
      _ = δ * (w * ((R : ℝ) + traceDegree κ x ξ))^2 := by rw [mul_assoc δ,← mul_pow]
      _ < δ * I ^ 2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hI (by positivity) (by decide)) hδ
      _ ≤ mixedLoss κ s ξ := by unfold I mixedLoss; linarith only [hle]
  refine ⟨a,1,ha,one_pos,F,fun S R hR hn ξ hm h ↦ ?_⟩
  obtain ⟨ht,hns⟩ := step S R hR hn ξ hm h
  exfalso
  apply hns
  rcases show cdim x = 0 ∨ cdim x = 1 by omega with hdim | hdim
  · rw [hdim] at hp
    have hz : κ.P ξ = 0 := (show (κ.P ξ).HasDeg 2 from κ.P_deg hm.choose_spec.curvature.type.deg).eq_zero_of_dim
      fun y _ ↦ ⟨0,hp y,by decide⟩
    rw [hz]; intro n e z hz v hv; simp [flat_apply]
  · rw [hdim] at hp
    obtain ⟨u,hu⟩ := projection_curve hp κ x hm.choose_spec.curvature
    have hb := primitivePart_scalar hp one_pos κ x hm.choose_spec.curvature hu
    rw [primitivePart,sub_eq_zero] at hb
    rw [hb]; intro m e z hz v hv
    rw [eval_smul,flat_apply,map_smul,smul_eq_mul,Complex.re_ofReal_mul,← flat_apply]
    exact mul_nonneg (div_nonneg (le_trans (by positivity) ht.le) (Nat.cast_nonneg _))
      (posCone_of (strict_kform κ e z hz) v hv).le

/-- On a finite test cone the second mixed mass has a uniform lower
bound in terms of the first. This also bounds the primitive loss from
above; the coefficient need not be small enough for strict positivity. -/
theorem finite_mixed_upper (hd : PureDim Z.ratPt (s+2))
    (τ : KForm Z.ratPt) (x : Z.ratPt) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : Finset (KForm Z.ratPt), ∀ ξ : Form Z.ratPt,
      Curvature ξ → (∀ σ ∈ U, -traceDegree τ x ξ ≤ traceDegree σ x ξ) →
      0 ≤ traceDegree τ x ξ ∧ mixedLoss τ s ξ ≤ C * (traceDegree τ x ξ)^2 := by
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  obtain ⟨a,ha,F,hF⟩ := finite_trace_separation hd τ τ x
  let := τ.normed
  let := τ.ips
  have hv := volume_pos hd τ x
  have hf : 0 < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let w := a⁻¹ + ‖τ.form‖ / (cdim x : ℝ)
  have hw : 0 < w := by unfold w; positivity
  refine ⟨(manifoldIntegral (τ.form ^ (s+2))).re * (s.factorial : ℝ) * w^2,
    by positivity,F,fun ξ c h ↦ ?_⟩
  have ht : a * ‖τ.P ξ‖ ≤ traceDegree τ x ξ := by
    by_cases hz : τ.P ξ = 0
    · simp [traceDegree,hz]
    have cp : Curvature (τ.P ξ) := ⟨τ.d_harmonic (τ.P_mem _),
      ⟨τ.P_deg c.type.deg,τ.P_hdeg c.type.hdeg⟩,by rw [← τ.P_bar,c.real]⟩
    have eq (σ : KForm Z.ratPt) : traceDegree σ x (τ.P ξ) = traceDegree σ x ξ := by
      rw [traceDegree,project_twice σ τ c.closed]; rfl
    have hsqrt : Real.sqrt (τ.metric (τ.P ξ) (τ.P ξ)).re = ‖τ.P ξ‖ := by
      rw [← show ‖τ.P ξ‖ ^ 2 = (τ.metric (τ.P ξ) (τ.P ξ)).re by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl,Real.sqrt_sq (norm_nonneg _)]
    rcases hF _ (τ.P_mem ξ) cp hz with ht|⟨σ,hσ,hn⟩
    · rw [eq,hsqrt] at ht
      exact ht.le
    · rw [eq,hsqrt] at hn
      exact (neg_lt_neg_iff.mp ((h σ hσ).trans_lt hn)).le
  have ht' := (mul_nonneg ha.le (norm_nonneg _)).trans ht
  have hp : ‖primitivePart τ x ξ‖ ≤ w * traceDegree τ x ξ := by
    unfold primitivePart
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg ht' (Nat.cast_nonneg _))]
    unfold w
    rw [add_mul,show ‖τ.form‖ / (cdim x : ℝ) * traceDegree τ x ξ =
      traceDegree τ x ξ / (cdim x : ℝ) * ‖τ.form‖ by ring]
    exact add_le_add_left ((le_inv_mul_iff₀ ha).mpr ht) _
  refine ⟨ht',?_⟩
  unfold mixedLoss
  rw [mixed_defect hd τ x c,← show ‖primitivePart τ x ξ‖ ^ 2 =
      (τ.metric (primitivePart τ x ξ) (primitivePart τ x ξ)).re by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl, mul_assoc _ (w ^ 2),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (mul_pos hv hf).le

/-- Finite mixed obstruction without a singular metric: a definitely
negative test or else a two-sided estimate, with the *same* constants
for all ranks, lines, and representatives. -/
theorem residual_mixed_alternative {Q : Z.X.Line} (hQ : Big Q)
    (κ : KForm Z.ratPt) (x : Z.ratPt) :
    ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧ ∃ U : Finset (KForm Z.ratPt),
      ∀ (S : Z.X.Line) (R : ℕ), 0 < R → ¬ Big (Q ^ R / S) →
      ∀ ξ : Form Z.ratPt, (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ →
        (∃ σ ∈ U, traceDegree σ x ξ < -(a * R)) ∨
        (2 ≤ cdim x ∧ a * R < traceDegree κ x ξ ∧
         b * ((R : ℝ) + traceDegree κ x ξ)^2 < mixedLoss κ (cdim x - 2) ξ ∧
         mixedLoss κ (cdim x - 2) ξ ≤ C * (traceDegree κ x ξ)^2) := by
  classical
  obtain ⟨a,b,ha,hb,F,hF⟩ := residual_finite_mixed_margin hQ κ x
  by_cases hx : 2 ≤ cdim x
  · let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
    have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := Z.ratPt))).mpr cdim_eventually
    have hp : PureDim Z.ratPt (cdim x - 2 + 2) := fun y ↦
      hasDim_iff.mpr ((loc.apply_eq_of_preconnectedSpace y x).trans (Nat.sub_add_cancel hx).symm)
    obtain ⟨C,hC,G,hG⟩ := finite_mixed_upper hp κ x
    refine ⟨a,b,C,ha,hb,hC,F ∪ G,fun S R hR hn ξ hm ↦ ?_⟩
    apply or_iff_not_imp_left.mpr
    intro h
    push Not at h
    obtain ⟨_,ht,hl⟩ := hF S R hR hn ξ hm (fun σ hσ ↦ h σ (Finset.mem_union_left _ hσ))
    exact ⟨hx,ht,hl,(hG ξ hm.choose_spec.curvature (fun σ hσ ↦
      (neg_le_neg ht.le).trans (h σ (Finset.mem_union_right _ hσ)))).2⟩
  refine ⟨a,b,1,ha,hb,one_pos,F,fun S R hR hn ξ hm ↦ ?_⟩
  apply Or.inl
  by_contra! h
  exact hx (hF S R hR hn ξ hm h).1
end Positive.Active.Deng.SatSingular
end

noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
  WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "ι₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁))
  (ModSh.Sub.subtype K₁)
open Deng.AlgebraicBlocks Deng.BlockRead Deng.SatSingular.GramImage
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "hK" => ModSh.FP.ft (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB)
local notation "hrK" => X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
set_option backward.isDefEq.respectTransparency true

variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (c : X.BlockComparison h ((X.weightFlag h j hb ht).grading ha (X.windowActive h j hb ht)) A)

open Deng.KernelSym Deng.SatPositive Kahler
local notation "W₁" => A.windowMatch hu j hb ht ha c
open Deng.SatSingular.GramImage.OpenRank
attribute [local irreducible] generalChart generalSystem
local notation "last₀" => Fin.last (l+1)
local notation "upper₀" => j + (Fin.val (last₀) : ℤ) + 1
local notation "J₁" => X.windowRead h j hb ht (BlockRead.Matched.index W₁)
local notation "g₁" => GramBound.plucker X.T.B.Z.π hK hrK hN (ι₁)
local notation "φ₁" => GramBound.weight (BlockRead.Matched.u W₁) (J₁) (g₁)
open Deng.SmoothMetric Deng.SatSingular
attribute [local instance] IsProjective.isProper

/-- Ambient, all-polarization inequality for the inverse *saturated*
determinant of the actual matched window. The upper rank condition is only
a detection test on the top index, not constancy of the saturation rank. -/
theorem window_sat_trace
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (τ : KForm (Z₁).ratPt) (x : (Z₁).ratPt) {ξ : Form (Z₁).ratPt}
    (hm : (frames ((Z₁).holLine cxPt (D₁)⁻¹)).HasMetric ξ) :
    0 ≤ traceDegree τ x ξ := by
  exact trace_of_rank_excision (φ := φ₁) (W₁).u (J₁) (S₁) (R₁)
    (X.r.generalSystem h X.T.B).snc (A.window_rankBad_codim hu j hb ht ha c h0)
    (fun B ↦ X.window_weight_extra h j hb ht (W₁) (ι₁) (S₁) (hK) (hrK) (hN) hj
      (X.T.lastSaturation_ambient C₁ i₁ hi₁ hL hB) (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB)
      (D₂ := B)) τ x hm

local notation "Q₁" => X.T.B.twist X.D (l+1)

/-- For the actual last saturation of a matched window, either a strict
integral slope is realized by a section or the loss is bounded away from
zero on the scale of the sum of rank and trace. No metric on an exceptional
stratum is required. -/
theorem window_sat_effective_or_gap
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (κ : KForm (Z₁).ratPt) (x : (Z₁).ratPt) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ((∃ d : ℕ, 0 < d ∧ Eff ((Q₁) ^ ((R₁)*d-1) / (D₁)^d)) ∨
       (2 ≤ cdim x ∧ ∀ ξ : Form (Z₁).ratPt, (frames ((Z₁).holLine cxPt (D₁)⁻¹)).HasMetric ξ →
        a * (R₁) < traceDegree κ x ξ ∧
        b * (((R₁) : ℝ) + traceDegree κ x ξ)^2 < mixedLoss κ (cdim x - 2) ξ)) := by
  have hQ' := X.T.big (l+1) (Nat.le_succ _)
  have hR := X.T.lastRank_pos C₁ i₁ hi₁ hL hB
  obtain ⟨a,b',ha',hb',F',hF⟩ := residual_finite_mixed_margin (Z := Z₁) hQ' κ x
  refine ⟨a,b',ha',hb',?_⟩
  by_cases hn : Big ((Q₁) ^ (R₁) / (D₁))
  · have := QuasiCompact.compactSpace_of_compactSpace (Z₁).π
    obtain ⟨d,hd,he⟩ := hn.exists_eff_div (Q₁)
    refine Or.inl ⟨d,hd,?_⟩
    have hp := Nat.mul_pos hR hd
    rw [div_pow,← pow_mul,div_right_comm] at he
    rwa [show (R₁)*d = ((R₁)*d-1)+1 from (Nat.sub_add_cancel hp).symm,
      pow_succ,mul_div_cancel_right] at he
  have gap (ξ : Form (Z₁).ratPt) (hm : (frames ((Z₁).holLine cxPt (D₁)⁻¹)).HasMetric ξ) :=
    hF (D₁) (R₁) hR hn ξ hm (fun σ _ ↦ le_trans (neg_nonpos.mpr
      (mul_nonneg ha'.le (Nat.cast_nonneg _))) (A.window_sat_trace hu j hb ht ha c hj h0 σ x hm))
  obtain ⟨ξ,_,hm⟩ := (frames ((Z₁).holLine cxPt (D₁)⁻¹)).metric
  exact Or.inr ⟨(gap ξ hm).1,fun η he ↦ (gap η he).2⟩

/-- Quantitative obstruction to failure of bigness on a matched sheet. -/
theorem window_sat_mixed_margin
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (κ : KForm (Z₁).ratPt) (x : (Z₁).ratPt) (hn : ¬ Big (canonical (Z₁).π)) :
    2 ≤ cdim x ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ ξ : Form (Z₁).ratPt, (frames ((Z₁).holLine cxPt (D₁)⁻¹)).HasMetric ξ →
        a * (R₁) < traceDegree κ x ξ ∧
        b * (((R₁) : ℝ) + traceDegree κ x ξ)^2 < mixedLoss κ (cdim x - 2) ξ := by
  obtain ⟨a,b',ha',hb',he|hg⟩ := A.window_sat_effective_or_gap hu j hb ht ha c hj h0 κ x
  · obtain ⟨d,hd,he⟩ := he
    have hr := X.T.lastRank_pos C₁ i₁ hi₁ hL hB
    exact (hn (X.T.big_of_sat_det_slope C₁ i₁ hi₁ hL hB (Nat.sub_lt (Nat.mul_pos hr hd) one_pos)
      (approximable_of_qEff he.qEff))).elim
  exact ⟨hg.1,a,b',ha',hb',hg.2⟩

open private volume_pos from DengBaseBigDim

/-- Lower bound on the second mixed mass of the genuine saturated
window, without assuming a positive metric at the edge, a small primitive
part, a failure of bigness, or a rank-one algebraic span. -/
theorem window_sat_mixed_second_lower
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (κ : KForm (Z₁).ratPt) (x : (Z₁).ratPt) {s : ℕ} (hd : cdim x = s+2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : Form (Z₁).ratPt, (frames ((Z₁).holLine cxPt (D₁)⁻¹)).HasMetric ξ →
      0 ≤ traceDegree κ x ξ ∧
      -(C * (traceDegree κ x ξ)^2) ≤ (manifoldIntegral (κ.form ^ s * ξ ^ 2)).re := by
  let : PreconnectedSpace (Z₁).ratPt := ((Z₁).preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := (Z₁).ratPt))).mpr cdim_eventually
  have hp : PureDim (Z₁).ratPt (s+2) := fun y ↦
    hasDim_iff.mpr ((loc.apply_eq_of_preconnectedSpace y x).trans hd)
  obtain ⟨C,hC,U,hU⟩ := finite_mixed_upper hp κ x
  have hv := volume_pos hp κ x
  refine ⟨C / (manifoldIntegral (κ.form ^ (s+2))).re,div_pos hC hv,fun ξ hm ↦ ?_⟩
  have htr := fun σ ↦ A.window_sat_trace hu j hb ht ha c hj h0 σ x hm
  have h := (hU ξ hm.choose_spec.curvature (fun σ _ ↦ (neg_nonpos.mpr (htr κ)).trans (htr σ))).2
  refine ⟨htr κ,?_⟩
  rw [div_mul_eq_mul_div,← neg_div,div_le_iff₀ hv]
  unfold mixedLoss at h
  linarith only [h,sq_nonneg (manifoldIntegral (κ.form ^ (s+1) * ξ)).re]

/-- In dimensions zero and one the separated branch is impossible. -/
theorem window_sat_effective_low_dim
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (x : (Z₁).ratPt) (hd : cdim x ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ Eff ((Q₁) ^ ((R₁)*d-1) / (D₁)^d) := by
  obtain ⟨ι,_,u,_⟩ := IsProjective.embedding (f := (Z₁).π)
  obtain ⟨ω₀,_⟩ := FS.reference (ι := ι)
  let κ := kform (Z₁) cxPt u ω₀
  obtain ⟨_,_,_,_,he|hg⟩ := A.window_sat_effective_or_gap hu j hb ht ha c hj h0 κ x
  · exact he
  exact ((by omega : ¬ 2 ≤ cdim x) hg.1).elim
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end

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
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
open Filter
section
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" q ":" i => r.degreeReadings h T.B q ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
open Deng.SatSingular Deng.SmoothMetric OAI.NumberTheory.Vojta.Geometry.Numerical

/-- A uniform obstruction for the true graph-tensor starts, without an
edge metric or a window comparison. The constants and test list are fixed
before the tensor degree on this sheet. A failed slope forces either a
negative trace of order rank, or a strictly positive trace and a two-sided
mixed estimate at the prescribed polarization. -/
theorem terminalSlope_mixed_alternative (κ : KForm T.B.Z.ratPt) (x : T.B.Z.ratPt) :
    ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧ ∃ U : Finset (KForm T.B.Z.ratPt),
    ∀ q : ℕ, ¬ TerminalSlope (h := h) (T := T) (n := q) →
    ∃ (m : ℕ) (_ : r.graphP₀ h q = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ q : j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg) (hi : i ≠ 0),
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := q) j).toLocalArrow T.B.active_snc).glue) ∧
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let chain := Chain.ofGrading B
      (∀ a, chain.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B q a y = ⊥) ∧
      ∃ (hlen : chain.p₀ ≤ l) (hv : (chain.piece chain.p₀).VB),
        let R := T.lastRank B i hi hlen hv
        let S := T.lastSatDet B i hi hlen hv
        0 < R ∧ ∀ ξ : Form T.B.Z.ratPt, (frames (T.B.Z.holLine cxPt S⁻¹)).HasMetric ξ →
          (∃ σ ∈ U, traceDegree σ x ξ < -(a * R)) ∨
          (2 ≤ cdim x ∧ a * R < traceDegree κ x ξ ∧
           b * ((R : ℝ) + traceDegree κ x ξ)^2 < mixedLoss κ (cdim x - 2) ξ ∧
           mixedLoss κ (cdim x - 2) ξ ≤ C * (traceDegree κ x ξ)^2) := by
  have hQ := T.big l (Nat.le_succ l)
  obtain ⟨a,b',C,ha,hb,hC,U,halt⟩ := residual_mixed_alternative (Z := T.B.Z) hQ κ x
  refine ⟨a,b',C,ha,hb,hC,U,fun q bad ↦ ?_⟩
  simp only [TerminalSlope,not_forall] at bad
  obtain ⟨m,hm,A,f,i,hi,hf,hw,hl,hv,hn⟩ := bad
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  let S := T.lastSatDet B i hi hl hv
  let R := T.lastRank B i hi hl hv
  have hr := T.lastRank_pos B i hi hl hv
  have := QuasiCompact.compactSpace_of_compactSpace T.B.Z.π
  have hbad : ¬ Big (T.B.twist D l ^ R / S) := by
    intro hbig
    obtain ⟨d,b,hbd,he⟩ := (residual_iff_eff hQ hr).mp hbig
    exact hn ⟨b,d,hbd,approximable_of_qEff he.qEff⟩
  exact ⟨m,hm,A,f,i,hi,hf,hw,hl,hv,hr,halt S R hr hbad⟩
end
end SelectedFrame.Restriction
end Positive.Active
end
