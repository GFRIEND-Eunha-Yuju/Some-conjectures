import DengCollarBridge
import DengGramBound

/-! # Normal slice orders and uniform SNC collar bounds

The determinant weight is only evaluated on the complement. The four-point
contact inequality there upgrades one-variable subpower growth along simple
normal discs to a locally uniform upper bound at **all** intersections. No
constant, rate or neighbourhood on those discs has to be uniform. In particular
one need not supply a separate estimate at multiple crossings.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.SatSingular
open Higgs.Plucker Kahler Metric
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section Disc
variable {u : ℂ → ℝ} {R ε : ℝ}

/-- The strict perturbation is computed with the same four-point quotient
as for the period columns. No mean value theorem for singular weights is needed. -/
theorem Contact.no_quad_max {z : ℂ} (h : Contact (fun t ↦ u (z + t))) (he : 0 < ε) :
    ¬ IsLocalMax (fun w ↦ u w + ε * ‖w‖ ^ 2) z := by
  rintro hm
  obtain ⟨g,b,hb,hl,hg,hs⟩ := h
  simp only [add_zero] at hg
  have ha : ∀ᶠ t in 𝓝 (0 : ℂ), g t + ε * ‖z + t‖ ^ 2 ≤ g 0 + ε * ‖z‖ ^ 2 := by
    have ht : Tendsto (fun t : ℂ ↦ z + t) (𝓝 0) (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z) (f := 𝓝 (0 : ℂ))).add tendsto_id
    filter_upwards [hs,ht.eventually hm] with t ht ht'
    rw [hg]; exact (add_le_add_left ht _).trans ht'
  have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi := ht.const_mul Complex.I
  rw [mul_zero] at hi
  have hneg := ht.neg
  have hin := hi.neg
  rw [neg_zero] at hneg hin
  suffices b ≤ -ε by linarith
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,ht.eventually ha,hneg.eventually ha,
    hi.eventually ha,hin.eventually ha] with t hn h₁ h₂ h₃ h₄
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (show t ≠ 0 from hn))
  rw [leviQuotient,div_le_iff₀ (by norm_num : (0:ℝ) < 4),div_le_iff₀ hp]
  have p := parallelogram_law_with_norm ℂ z t
  have q := parallelogram_law_with_norm ℂ z (Complex.I * t)
  rw [norm_mul,Complex.norm_I,one_mul] at q
  rw [sub_eq_add_neg] at p q
  linarith only [h₁,h₂,h₃,h₄,congrArg (fun a : ℝ ↦ ε * a) p,congrArg (fun a : ℝ ↦ ε * a) q]

/-- Each fixed positive logarithmic penalty forces decay at the puncture. -/
theorem disc_pole (hs : Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ Real.exp (u t))) (he : 0 < ε) :
    Tendsto (fun t ↦ u t + ε * lns t) (𝓝[≠] 0) atBot := by
  obtain ⟨C,hC,h⟩ := hs ε he
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < ‖t‖ :=
    by filter_upwards [self_mem_nhdsWithin] with t ht using norm_pos_iff.mpr ht
  have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn := ht.norm
  rw [norm_zero] at hn
  have hl := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hn,hp⟩)
  refine tendsto_atBot.mpr fun a ↦ ?_
  filter_upwards [h,hp,hl.eventually (eventually_le_atBot ((a - Real.log C) / ε))]
    with t h₁ h₂ h₃
  have hh := Real.log_le_log (Real.exp_pos _) h₁
  rw [Real.log_exp,Real.log_mul hC.ne' (Real.rpow_pos_of_pos h₂ _).ne',Real.log_rpow h₂] at hh
  rw [lns,Real.log_pow]
  push_cast
  change Real.log ‖t‖ ≤ _ at h₃
  linarith only [hh,(le_div_iff₀ he).mp h₃]

private theorem outer_max {v : ℂ → ℝ}
    (hc : ∀ t, t ≠ 0 → ‖t‖ ≤ R → ContinuousAt v t)
    (hp : Tendsto v (𝓝[≠] 0) atBot)
    (hm : ∀ t, t ≠ 0 → ‖t‖ < R → ¬ IsLocalMax v t)
    {z : ℂ} (hz : z ≠ 0) (hzR : ‖z‖ ≤ R) : ∃ w : ℂ, ‖w‖ = R ∧ v z ≤ v w := by
  have hsmall := eventually_nhdsWithin_iff.mp (hp.eventually (eventually_lt_atBot (v z)))
  obtain ⟨δ,hδ,hsmall⟩ := nhds_basis_closedBall.mem_iff.mp hsmall
  have hs (t : ℂ) (ht : t ≠ 0) (h : v z ≤ v t) : δ < ‖t‖ := by
    by_contra! he
    exact h.not_gt (hsmall (show t ∈ closedBall 0 δ by simpa [mem_closedBall] using he) ht)
  let K := closedBall (0 : ℂ) R ∩ {t : ℂ | δ ≤ ‖t‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hz' : z ∈ K := ⟨by simpa [mem_closedBall], (hs z hz le_rfl).le⟩
  have ne (t : ℂ) (ht : t ∈ K) : t ≠ 0 := norm_pos_iff.mp (hδ.trans_le ht.2)
  have le (t : ℂ) (ht : t ∈ K) : ‖t‖ ≤ R := by simpa [mem_closedBall] using ht.1
  obtain ⟨w,hw,hw'⟩ := hk.exists_isMaxOn ⟨z,hz'⟩
    (fun t ht ↦ (hc t (ne t ht) (le t ht)).continuousWithinAt)
  refine ⟨w,(le w hw).eq_or_lt.resolve_right (fun h ↦ hm w (ne w hw) h (hw'.isLocalMax ?_)),hw' hz'⟩
  exact inter_mem (closedBall_mem_nhds_of_mem (by simpa [mem_ball] using h))
    (continuous_norm.continuousAt.eventually (le_mem_nhds (hs w (ne w hw) (hw' hz'))))

/-- Sharp punctured disc maximum principle. There is no additive loss: take
both the logarithmic barrier and the strictly positive perturbation to zero. -/
theorem disc_le_of_slow
    (hc : ∀ t, t ≠ 0 → ‖t‖ ≤ R → ContinuousAt u t)
    (h : ∀ t, t ≠ 0 → ‖t‖ < R → Contact (fun s ↦ u (t + s)))
    (hs : Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ Real.exp (u t)))
    {B : ℝ} (hb : ∀ t, ‖t‖ = R → u t ≤ B)
    {z : ℂ} (hz : z ≠ 0) (hzR : ‖z‖ ≤ R) : u z ≤ B := by
  have step (e : ℝ) (he : 0 < e) :
      u z + e * lns z + e * ‖z‖ ^ 2 ≤ B + e * Real.log (R ^ 2) + e * R ^ 2 := by
    let v := fun t ↦ u t + e * lns t + e * ‖t‖ ^ 2
    have hcont (t : ℂ) (ht : t ≠ 0) (htR : ‖t‖ ≤ R) : ContinuousAt v t := by
      have hl : ContinuousAt lns t := (continuousAt_id.norm.pow 2).log
        (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))
      exact ((hc t ht htR).add (continuousAt_const.mul hl)).add
        (continuousAt_const.mul (continuousAt_id.norm.pow _))
    have hp : Tendsto v (𝓝[≠] 0) atBot := (disc_pole hs he).atBot_add
      ((continuous_const.mul (continuous_norm.pow 2)).continuousWithinAt.tendsto)
    have hm (t : ℂ) (ht : t ≠ 0) (htR : ‖t‖ < R) : ¬ IsLocalMax v t := by
      have hl : Contact (fun s : ℂ ↦ lns (t + s)) := Contact.lns_of_unit
        (analyticAt_const.add analyticAt_id) (by simpa)
      exact Contact.no_quad_max (u := fun a ↦ u a + e * lns a)
        ((h t ht htR).add (hl.scale he.le)) he
    obtain ⟨w,hw,hw'⟩ := outer_max hcont hp hm hz hzR
    refine hw'.trans ?_
    simp only [v,lns,hw]
    exact add_le_add_left (add_le_add_left (hb w hw) _) _
  have hlim (a b c : ℝ) : Tendsto (fun e : ℝ ↦ a + e * b + e * c) (𝓝[>] 0) (𝓝 a) := by
    have ht : Tendsto (fun e : ℝ ↦ e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero] using ((ht.mul_const b).const_add a).add (ht.mul_const c)
  apply le_of_tendsto_of_tendsto (hlim _ (lns z) (‖z‖ ^ 2)) (hlim _ (Real.log (R ^ 2)) (R ^ 2))
  filter_upwards [self_mem_nhdsWithin] with e he using step e he
end Disc

section Polydisc
variable {n : ℕ} {x : Cn n} {u : Cn n → ℝ}

private theorem analytic_update (z : Cn n) (i : Fin n) (t : ℂ) :
    AnalyticAt ℂ (fun a ↦ update z i a) t := by
  have h : (fun a ↦ update z i a) =
      (fun a : ℂ ↦ z + (a - z i) • Pi.single i (1 : ℂ)) := by
    ext a j
    by_cases he : j = i
    · subst j; simp
    · simp [he]
  rw [h]
  exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)

/-- The face estimates let all other coordinates be fixed nonzero numbers.
Take the maximum successively, always staying in this situation; only the
final distinguished boundary needs a compactness estimate. -/
theorem bounded_polydisc
    (hc : ∀ᶠ z in 𝓝 x, (∀ i, z i ≠ 0) → ContinuousAt u z ∧
      ∀ i, Contact (fun t ↦ u (update z i (z i + t))))
    (hs : ∀ᶠ z in 𝓝 x, ∀ i, z i = 0 → (∀ j, j ≠ i → z j ≠ 0) →
      Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ Real.exp (u (update z i t)))) :
    ∃ B, ∀ᶠ z in 𝓝 x, (∀ i, z i ≠ 0) → u z ≤ B := by
  have hu : ∀ᶠ z in 𝓝 x, ∀ i, x i ≠ 0 → z i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : x i = 0
    · exact .of_forall fun _ he ↦ (he hi).elim
    exact ((continuous_apply i).continuousAt.eventually_ne hi).mono fun _ hz _ ↦ hz
  obtain ⟨R,hR,hh⟩ := nhds_basis_closedBall.mem_iff.mp (hu.and (hc.and hs))
  let K := closedBall x R ∩ ⋂ i : Fin n, ⋂ _ : x i = 0, {z : Cn n | ‖z i‖ = R}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right <|
    isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i).norm continuous_const
  have hk' : ContinuousOn u K := by
    intro z hz
    apply ((hh hz.1).2.1 ?_).1.continuousWithinAt
    intro i
    by_cases hi : x i = 0
    · have he : ‖z i‖ = R := Set.mem_iInter.mp (Set.mem_iInter.mp hz.2 i) hi
      exact norm_pos_iff.mp (he.symm ▸ hR)
    exact (hh hz.1).1 i hi
  obtain ⟨B,hB⟩ := hk.bddAbove_image hk'
  have step (s : Finset (Fin n)) (z : Cn n) (hz : z ∈ closedBall x R)
      (hn : ∀ i, z i ≠ 0) (hf : ∀ i, x i = 0 → i ∉ s → ‖z i‖ = R) : u z ≤ B := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
      exact hB ⟨z,⟨hz,Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun hi ↦
        hf i hi (Finset.notMem_empty _)⟩,rfl⟩
    | @insert i s hi ih =>
      by_cases hx : x i = 0
      · have hz' := mem_closedBall.mp hz
        rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hR.le] at hz'
        have mem (t : ℂ) (ht : ‖t‖ ≤ R) : update z i t ∈ closedBall x R := by
          rw [mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hR.le]
          intro j
          by_cases he : j = i
          · subst j; simpa [hx]
          simpa only [Pi.sub_apply,update_of_ne he] using hz' j
        have ne (t : ℂ) (ht : t ≠ 0) (j : Fin n) : update z i t j ≠ 0 := by
          by_cases he : j = i
          · simpa only [he,update_self]
          rw [update_of_ne he]; exact hn j
        have h₀ := (hh (mem 0 (by simpa using hR.le))).2.2 i (update_self _ _ _) (by
          intro j hj; rw [update_of_ne hj]; exact hn j)
        simp only [update_idem] at h₀
        have hu' : ‖z i‖ ≤ R := by simpa [hx] using hz' i
        have hd := disc_le_of_slow (u := fun t ↦ u (update z i t)) (R := R) (B := B)
          (fun t ht ht' ↦ ((hh (mem t ht')).2.1 (ne t ht)).1.comp
            (analytic_update z i t).continuousAt)
          (fun t ht ht' ↦ by simpa only [update_self,update_idem] using
            ((hh (mem t ht'.le)).2.1 (ne t ht)).2 i) h₀ (fun t ht ↦ by
            have ht' : t ≠ 0 := norm_pos_iff.mp (ht.symm ▸ hR)
            apply ih _ (mem t ht.le) (ne t ht')
            intro j hj hj'
            by_cases he : j = i
            · simpa only [he,update_self]
            rw [update_of_ne he]
            exact hf j hj (by simp [he,hj'])) (hn i) hu'
        simpa using hd
      · apply ih z hz hn
        intro j hj hj'
        exact hf j hj (by simp [show j ≠ i from fun he ↦ hx (he ▸ hj),hj'])
  refine ⟨B,?_⟩
  filter_upwards [closedBall_mem_nhds x hR] with z hz hn
  exact step Finset.univ z hz hn fun i _ hi ↦ (hi (Finset.mem_univ _)).elim
end Polydisc

section Normal
variable {Z : SchFT ℂ} {D : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ}
  {y : Z.ratPt} {f : Z.ratPt → ℂ}
local notation "L" => frames (Z.holLine cxPt A)

/-- Only germs for which a reduced equation restricts to a nonzero multiple
of the parameter are tested. The frame can even depend on the disc. -/
def NormalOrder (D : Set Z.X) (A : Z.X.Line) (φ : Z.ratPt → ℝ) : Prop :=
  ∀ y : Z.ratPt, y.val.support ∈ D → ∀ (a : Equation D y) (γ : ℂ → Z.ratPt),
    HolAt γ 0 → γ 0 = y → ∀ d : ℂ, d ≠ 0 → (∀ᶠ t in 𝓝 0, a.evalFn (γ t) = d * t) →
    ∃ f, (frames (Z.holLine cxPt A)).frame f y ∧
      Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ Real.exp (φ (γ t) - lns (f (γ t))))

/-- Uniform over all approaches in the complement and in every local frame.
No lower bound and no value on the divisor are part of this conclusion. -/
def BoundedAtEdge (D : Set Z.X) (A : Z.X.Line) (φ : Z.ratPt → ℝ) : Prop :=
  ∀ y : Z.ratPt, y.val.support ∈ D → ∀ f, (frames (Z.holLine cxPt A)).frame f y →
    ∃ B, ∀ᶠ z in away D y, φ z - lns (f z) ≤ B

theorem SlowAtEdge.normalOrder (hd : IsClosed D) (hs : SlowAtEdge D A φ) : NormalOrder D A φ := by
  intro y hy a γ hg h₀ d hd' he
  obtain ⟨f,b,hf,hb⟩ := hs y hy
  have ht : Tendsto γ (𝓝[≠] 0) (𝓝 y) := h₀ ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he' := he.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have hu : Tendsto γ (𝓝[≠] 0) (away D y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin,he',ht.eventually (a.eventually_off_iff hd)]
      with t hn h h' using h'.mpr (h ▸ mul_ne_zero hd' hn)
  have ha := (Slow.equation_iff_of_tendsto (f := id) (l := away D y) tendsto_id hd b a _).mp hb
  refine ⟨f,hf,ha.pullback hu (norm_pos_iff.mpr hd') Nat.one_pos ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t hn using norm_pos_iff.mpr hn
  filter_upwards [he'] with t h
  change ‖d‖ * ‖t‖ ^ 1 ≤ ‖a.evalFn (γ t)‖
  rw [h,norm_mul,pow_one]

/-- Change the slice frame without making it into a unit-valued function
itself: only the quotient of two frames is holomorphic. -/
theorem NormalOrder.in_frame (hs : NormalOrder D A φ) (hy : y.val.support ∈ D)
    (a : Equation D y) {γ : ℂ → Z.ratPt} (hg : HolAt γ 0) (h₀ : γ 0 = y)
    {d : ℂ} (hd : d ≠ 0) (he : ∀ᶠ t in 𝓝 0, a.evalFn (γ t) = d * t) (hf : (L).frame f y) :
    Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ Real.exp (φ (γ t) - lns (f (γ t)))) := by
  obtain ⟨g,hg',h⟩ := hs y hy a γ hg h₀ d hd he
  have ht : Tendsto γ (𝓝[≠] 0) (𝓝 y) := h₀ ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let b := fun t ↦ ‖(g / f) (γ t)‖ ^ 2
  have hb : Tendsto b (𝓝[≠] 0) (𝓝 (‖(g / f) y‖ ^ 2)) :=
    ((((L).ratio hg' hf).continuousAt.tendsto.comp ht).norm.pow _)
  apply (h.bounded_mul (b := b) (B := ‖(g / f) y‖ ^ 2 + 1) (by positivity)
    ((hb.eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le)
    (.of_forall fun _ ↦ (Real.exp_pos _).le)).mono
  filter_upwards [ht.eventually ((L).persist hf),ht.eventually ((L).persist hg')] with t ht ht'
  have hn := (L).ne_zero ht
  have hn' := div_ne_zero ((L).ne_zero ht') hn
  have hv := lns_mul hn' hn
  rw [div_mul_cancel₀ _ hn] at hv
  have he : Real.exp (lns (g (γ t) / f (γ t))) = b t :=
    Real.exp_log (sq_pos_of_pos (norm_pos_iff.mpr hn'))
  rw [← he,← Real.exp_add,hv]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- SNC maximum principle for the original weight, not for a regularized
replacement. Each sliced centre uses the same generator as the chart centre
by `logLocus`; there is no product-growth assumption on any intersection. -/
theorem NormalOrder.bounded (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hg : ∀ y : Z.ratPt, y.val.support ∉ D → Good L φ y) (hs : NormalOrder D A φ) :
    BoundedAtEdge D A φ := by
  intro y _ f hf
  obtain ⟨a,n,c,hc,he⟩ := snc_log_equation hd y
  obtain ⟨g,hg',hl,hr⟩ := hc.exists_inverse
  have ht : Tendsto g (𝓝 (c y)) (𝓝 y) := by
    have e : g (c y) = y := hl.self_of_nhds
    simpa only [e] using hg'.continuousAt.tendsto
  let u := fun z : Cn n ↦ φ (g z) - lns (f (g z))
  have ho : ∀ᶠ z in 𝓝 (c y), (g z).val.support ∉ D ↔ ∀ i, z i ≠ 0 := by
    filter_upwards [ht.eventually (a.eventually_off_iff hd.isClosed),hr] with z hz hz'
    change c (g z) = z at hz'
    simp only [hz,he,hz',Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left]
  have h₁ : ∀ᶠ z in 𝓝 (c y), (∀ i, z i ≠ 0) → ContinuousAt u z ∧
      ∀ i, Contact (fun t ↦ u (update z i (z i + t))) := by
    filter_upwards [ho,hg'.eventually,ht.eventually ((L).persist hf)] with z hz hgz hfz hn
    obtain ⟨hsm,htest⟩ := hg _ (hz.mpr hn) _ hfz
    refine ⟨hsm.continuousAt.comp hgz.continuousAt,fun i ↦ ?_⟩
    let w := fun t : ℂ ↦ update z i (z i + t)
    have hw : w 0 = z := by simp [w]
    have han : AnalyticAt ℂ w 0 := (analytic_update z i (z i + 0)).comp
      (f := fun t : ℂ ↦ z i + t) (analyticAt_const.add analyticAt_id)
    have hgw : HolAt g (w 0) := hw.symm ▸ hgz
    exact htest (g ∘ w) (hgw.comp (holAt_of_analyticAt han)) (congrArg g hw)
  have h₂ : ∀ᶠ z in 𝓝 (c y), ∀ i, z i = 0 → (∀ j, j ≠ i → z j ≠ 0) →
      Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ Real.exp (u (update z i t))) := by
    filter_upwards [ho,hg'.eventually,ht.eventually ((L).persist hf),hr.eventuallyEq_nhds,
      ht.eventually (a.logLocus_mem hc.holAt)] with z hz hgz hfz hrz ha i hi hn
    obtain ⟨_,b,hb⟩ := ha
    let w := fun t : ℂ ↦ update z i t
    have hw : w 0 = z := by simp [w,← hi]
    have hgw : HolAt g (w 0) := hw.symm ▸ hgz
    have hγ := hgw.comp (holAt_of_analyticAt (analytic_update z i 0))
    let d := ∏ j ∈ Finset.univ.erase i, z j
    have hd' : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ hn j (Finset.mem_erase.mp hj).1
    have hy : (g z).val.support ∈ D := by by_contra h; exact hz.mp h i hi
    refine hs.in_frame hy b (γ := g ∘ w) hγ (congrArg g hw) hd' ?_ hfz
    have hw' : Tendsto w (𝓝 0) (𝓝 z) := hw ▸ (analytic_update z i 0).continuousAt.tendsto
    filter_upwards [hw'.eventually hrz] with t ht'
    change c (g (w t)) = w t at ht'
    have hb' : b.evalFn = a.evalFn := by unfold Equation.evalFn; rw [hb]
    rw [hb',he,comp_apply,ht',← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    unfold w
    rw [update_self]
    exact congrArg (· * t) (Finset.prod_congr rfl fun j hj ↦ update_of_ne (Finset.mem_erase.mp hj).1 _ _)
  obtain ⟨B,hB⟩ := bounded_polydisc h₁ h₂
  refine ⟨B,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hc.holAt.continuousAt.tendsto.eventually (ho.and hB),hl] with z hz hz' hn
  change g (c z) = z at hz'
  have hb := hz.2 (hz.1.mp (by rwa [hz']))
  simpa only [u,hz'] using hb

/-- In the presence of `Good` the original subpower condition in fact gives
exponent zero, also when several components meet. -/
theorem SlowAtEdge.bounded (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hg : ∀ y : Z.ratPt, y.val.support ∉ D → Good L φ y) (hs : SlowAtEdge D A φ) :
    BoundedAtEdge D A φ := (hs.normalOrder hd.isClosed).bounded hd hg

theorem BoundedAtEdge.slow (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : BoundedAtEdge D A φ) : SlowAtEdge D A φ := by
  intro y hy
  obtain ⟨f,hf⟩ := (L).cover y
  obtain ⟨a⟩ := equation_exists hc y
  obtain ⟨B,hB⟩ := h y hy f hf
  refine ⟨f,a,hf,fun ε he ↦ ⟨Real.exp B,Real.exp_pos _,?_⟩⟩
  have ht := a.holAt_evalFn.continuousAt.tendsto.norm
  rw [a.evalFn_zero hd hy,norm_zero] at ht
  filter_upwards [hB,a.pos hd,(ht.eventually_lt_const one_pos).filter_mono nhdsWithin_le_nhds]
    with z hz hz' h1
  exact (Real.exp_le_exp.mpr hz).trans <| le_mul_of_one_le_right (Real.exp_pos _).le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz' h1.le (neg_nonpos.mpr he.le))

theorem normalOrder_iff_slow (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hg : ∀ y : Z.ratPt, y.val.support ∉ D → Good L φ y) :
    NormalOrder D A φ ↔ SlowAtEdge D A φ :=
  ⟨fun h ↦ (h.bounded hd hg).slow hd.isClosed hd.isCartier,fun h ↦ h.normalOrder hd.isClosed⟩
end Normal

open SatPositive
section Crossings
variable {Z : SchFT ℂ} {ι : Type} {A : Z.X.Line} {I : ι → Z.X.IdealSheafData}

/-- On each nontrivial stratum it suffices to test one normal parameter
at a time. There is no estimate at multiple crossings, either in the
ambient space or on any of the intersections in the induction. -/
theorem generated_of_snc_normal [IsProjective Z.π] (hI : Z.π.SNC I) {D : Set Z.X}
    (hD : ∀ x, x ∈ D ↔ ∃ j, x ∈ (I j).support)
    {φ : Z.ratPt → ℝ} (h : ∀ y : Z.ratPt, y.val.support ∉ D →
      Good (frames (Z.holLine cxPt A)) φ y) (hs : NormalOrder D A φ)
    (hp : ∀ s : Set ι, s.Nonempty → Infinite (crossIdeal I s).subscheme →
      ∃ ψ, (∀ y : (onComponent (crossIdeal I s)).ratPt, y.val.support ∉ deeper I s →
        Good (frames ((onComponent (crossIdeal I s)).holLine cxPt
          ((crossIdeal I s).subschemeι.lineMap A))) ψ y) ∧
        NormalOrder (Z := onComponent (crossIdeal I s)) (deeper I s)
          ((crossIdeal I s).subschemeι.lineMap A) ψ) :
    ∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated := by
  have hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D := ⟨ι,I,hI,hD⟩
  refine generated_of_snc_weights hI hD h ((normalOrder_iff_slow hd h).mp hs) ?_
  intro s hne hinf
  obtain ⟨ψ,hψ,hord⟩ := hp s hne hinf
  let J := crossIdeal I s
  let Y := onComponent J
  let R := fun j : ↥(sᶜ) ↦ (I j.val).comap J.subschemeι
  have hr : Y.π.SNC R := hI.stratum s J.ker_subschemeι
  have hd' : OAI.NumberTheory.Vojta.Geometry.SNC Y.π (deeper I s) := ⟨_,R,hr,fun _ ↦ Iff.rfl⟩
  exact ⟨ψ,hψ,(normalOrder_iff_slow hd' hψ).mp hord⟩
end Crossings

namespace GramCover
variable {Z : SchFT ℂ} {D : Set Z.X} {A : Z.X.Line} {r : ℕ} {ι : Type} {C : GramCover D A r ι}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X : Scheme.{0}} {E N : ModSh.{0,0,0} X.𝒪} {θ : E.Hom N} {S : E.Sub}
    {ρ : Z.ratPt → X.pt ℂ}

theorem Interior.bounded (hi : C.Interior M θ S ρ) (hk : S ≤ θ.ker)
    (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D) (he : C.Diagonals) :
    BoundedAtEdge D A C.weight :=
  (hi.slow hd.isClosed (hi.entries he)).bounded hd fun y hy ↦ (hi.gramAt hd.isClosed y hy).good hk

/-- A bound on the actual determinant in *every* chart containing the
centre, even if the original diagonal estimates used a different chart. -/
theorem Interior.det_bounded (hi : C.Interior M θ S ρ) (hk : S ≤ θ.ker)
    (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D) (he : C.Diagonals)
    {y : Z.ratPt} (hy : y.val.support ∈ D) {i : ι} (hi' : y ∈ C.region i) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in away D y, ‖(C.mat i z).det‖ ≤ B := by
  obtain ⟨b,hb⟩ := hi.bounded hk hd he y hy _ (C.regular i y hi')
  refine ⟨Real.exp b,Real.exp_pos _,?_⟩
  filter_upwards [hb,((C.opened i).eventually_mem hi').filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ z in away D y, z.val.support ∉ D from self_mem_nhdsWithin] with z h hz' hz
  have hf := pow_pos (norm_pos_iff.mpr ((frames _).ne_zero (C.regular i z hz'))) 2
  have h' := Real.exp_le_exp.mpr h
  rw [weight,Real.exp_sub,Real.exp_log (hi.positive z hz),lns,Real.exp_log hf,C.size_eq hz' hz,
    mul_div_cancel_left₀ _ hf.ne'] at h'
  exact h'
end GramCover

namespace GramBound
open KernelSym TorsionDet GramTransition
variable {Z : SchFT ℂ} {D : Set Z.X} {r : ℕ} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    [IsIntegral Z.X] [Smooth Z.π] {E N : ModSh.{0,0,0} Z.X.𝒪}
    (j : E.Hom N) (u : ModSh.Map (Z.π.anHolMap cxPt) N B)
    (hE : E.FT) (hr : genericRank E = r) (hN : N.VB)
    {k : ℕ} (R : GeneralSNC.Descent.System D k)
    {P : ModSh.{0,0,0} (HolSheaf Z.ratPt)} (b : P.Hom R.bundle)
    (q : P.Hom B) (hq : ∀ z, Surjective (q z))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {T : ModSh.{0,0,0} Z.X.𝒪} {θ : N.Hom T} {S : N.Sub}
local notation "J₀" => quotientRead R b q hq
local notation "g₀" => plucker Z.π hE hr hN j
local notation "D₀" => detLine Z.π hE hr

/-- Unlike the abstract Gram-cover argument this uses no diagonal or
boundary estimate as input. The zero-weight lattice controls the regular
Plücker section, and the polarised open columns give the contact inequality. -/
theorem subquotient_bounded (hk : S ≤ θ.ker)
    (hi : ∀ p : Off D, ∃ v : Fin r → E.Raw, (∀ i, E.RegAt p.val.val.support (v i)) ∧
      ColumnAt M θ S r p.val.val (matrix j u J₀ v) p.val) :
    (∀ p : Off D, 0 < density u J₀ g₀ p 1) ∧
    (∀ z : Z.ratPt, z.val.support ∉ D → Good (frames (Z.holLine cxPt D₀⁻¹)) (weight u J₀ g₀) z) ∧
      BoundedAtEdge D D₀⁻¹ (weight u J₀ g₀) := by
  have hp (p : Off D) : 0 < density u J₀ g₀ p 1 := by
    obtain ⟨v,_,hc⟩ := hi p
    exact (frame_of_columns u J₀ g₀ p (volume hE hr v)
      (density_volume j u J₀ hE hr hN v p) hc).2
  have hg (z : Z.ratPt) (hz : z.val.support ∉ D) :
      Good (frames (Z.holLine cxPt D₀⁻¹)) (weight u J₀ g₀) z := by
    obtain ⟨v,hv,hc⟩ := hi ⟨z,hz⟩
    exact (gramAt_of_section u J₀ g₀ R.snc.isClosed hp ⟨z,hz⟩ (volume_reg hE hr hv)
      (density_volume j u J₀ hE hr hN v) hc).good hk
  have hb := slowAtEdge u J₀ g₀ R.snc.isClosed R.snc.isCartier
    (fun _ _ a _ hv ↦ quotientRead_slow R b q hq hv a) hp
  exact ⟨hp,hg,hb.bounded R.snc hg⟩

/-- Exponent zero for the actual squared exterior norm in an algebraic
frame. The centre may lie in the base locus of the extended Plücker map. -/
theorem subquotient_density_bounded (hk : S ≤ θ.ker)
    (hi : ∀ p : Off D, ∃ v : Fin r → E.Raw, (∀ i, E.RegAt p.val.val.support (v i)) ∧
      ColumnAt M θ S r p.val.val (matrix j u J₀ v) p.val)
    {y : Z.ratPt} (hy : y.val.support ∈ D) {s : Z.X.𝒪.Rawˣ} (hs : (D₀).RegAt y.val.support s.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in punct D y, density u J₀ g₀ p (s.val p.val.val.support) ≤ c := by
  obtain ⟨hp,_,hb⟩ := subquotient_bounded j u hE hr hN R b q hq hk hi
  obtain ⟨c,hc⟩ := hb y hy _ (inverse_frame (y := y) hs)
  refine ⟨Real.exp c,Real.exp_pos _,?_⟩
  have ht : Tendsto (fun p : Off D ↦ p.val) (punct D y) (away D y) := tendsto_comap
  filter_upwards [ht.eventually hc] with p h
  have hn := (s.isUnit.map p.val.val.eval).ne_zero
  have he := pow_pos (norm_pos_iff.mpr (inv_ne_zero hn)) 2
  have h' := Real.exp_le_exp.mpr h
  rw [weight_off,Real.exp_sub,Real.exp_log (hp p),lns] at h'
  erw [Real.exp_log he,norm_inv,inv_pow,div_inv_eq_mul,mul_comm] at h'
  rw [density_scale]
  exact h'
end GramBound

#print axioms Contact.no_quad_max
#print axioms disc_pole
#print axioms outer_max
#print axioms disc_le_of_slow
#print axioms analytic_update
#print axioms bounded_polydisc
#print axioms NormalOrder
#print axioms BoundedAtEdge
#print axioms SlowAtEdge.normalOrder
#print axioms NormalOrder.in_frame
#print axioms NormalOrder.bounded
#print axioms SlowAtEdge.bounded
#print axioms BoundedAtEdge.slow
#print axioms normalOrder_iff_slow
#print axioms generated_of_snc_normal
#print axioms GramCover.Interior.bounded
#print axioms GramCover.Interior.det_bounded
#print axioms GramBound.subquotient_bounded
#print axioms GramBound.subquotient_density_bounded
end Positive.Active.Deng.SatSingular

/-! ## The actual inverse determinant of the saturation in the last kernel -/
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
local notation "Δ₁" => X.T.B.μ.hom ⁻¹' X.W.edge
local notation "N₁" => Chain.piece (Chain.ofGrading C₁) k₁
local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "ι₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁))
  (ModSh.Sub.subtype K₁)

local notation "J₁" => X.T.B.boundary.J

/-- Uniform local collar estimate for the actual Gram determinant. -/
theorem gram_det_bounded {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    {y : X.T.B.Z.ratPt} (hy : y.val.support ∈ Δ₁) {i : ι} (hi' : y ∈ C.region i) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in away Δ₁ y, ‖(C.mat i z).det‖ ≤ B :=
  hi.det_bounded (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB) X.T.B.full_snc he hy hi'

/-- Only simple normal tests on the positive-dimensional strata remain.
The twist downstairs is independent of the exponent. -/
theorem gram_generated_of_normal {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : ∀ s, Set.Nonempty s → Infinite (crossIdeal J₁ s).subscheme →
      ∃ ψ, (∀ y : (onComponent (crossIdeal J₁ s)).ratPt, y.val.support ∉ deeper J₁ s →
        Good (frames ((onComponent (crossIdeal J₁ s)).holLine cxPt
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹))) ψ y) ∧
        NormalOrder (Z := onComponent (crossIdeal J₁ s)) (deeper J₁ s)
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹) ψ) :
    ∃ T : X.T.B.Z.X.Line, ∀ m : ℕ, (T * D₁⁻¹ ^ m).GloballyGenerated := by
  have hd := X.T.B.full_snc.isClosed
  have hk := X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB
  have hsnc : X.T.B.Z.π.SNC J₁ := X.T.B.μ.over ▸ X.T.B.boundary.hs
  exact generated_of_snc_normal (D := Δ₁) hsnc X.T.B.boundary.support
    (fun y hy ↦ (hi.gramAt hd y hy).good hk) ((hi.slow hd (hi.entries he)).normalOrder hd) hp

theorem gram_collars_of_normal {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : ∀ s, Set.Nonempty s → Infinite (crossIdeal J₁ s).subscheme →
      ∃ ψ, (∀ y : (onComponent (crossIdeal J₁ s)).ratPt, y.val.support ∉ deeper J₁ s →
        Good (frames ((onComponent (crossIdeal J₁ s)).holLine cxPt
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹))) ψ y) ∧
        NormalOrder (Z := onComponent (crossIdeal J₁ s)) (deeper J₁ s)
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹) ψ) : ∃ T, FixedCollars Δ₁ D₁⁻¹ T := by
  obtain ⟨T,hT⟩ := A.gram_generated_of_normal hu C hi he hp
  exact ⟨T,fixedCollars_of_generated hT Δ₁⟩

theorem block_of_gram_normal {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : ∀ s, Set.Nonempty s → Infinite (crossIdeal J₁ s).subscheme →
      ∃ ψ, (∀ y : (onComponent (crossIdeal J₁ s)).ratPt, y.val.support ∉ deeper J₁ s →
        Good (frames ((onComponent (crossIdeal J₁ s)).holLine cxPt
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹))) ψ y) ∧
        NormalOrder (Z := onComponent (crossIdeal J₁ s)) (deeper J₁ s)
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹) ψ) : X.BlockDet := by
  obtain ⟨_,hw⟩ := A.gram_collars_of_normal hu C hi he hp
  exact A.block_of_gram_cover hu C hi he hw

/-- The zero-weight lattice and the regular polarised columns on the open
sheet give a weight with no blow-up along the full SNC boundary. This does
not take diagonal growth, generation, or a collar as an assumption. -/
theorem plucker_weight_bounded {B P' : ModSh.{0,0,0} (HolSheaf X.T.B.Z.ratPt)}
    (u : ModSh.Map (X.T.B.Z.π.anHolMap cxPt) N₁ B)
    {k : ℕ} (R' : Higgs.Plucker.GeneralSNC.Descent.System Δ₁ k) (a : P'.Hom R'.bundle)
    (q : P'.Hom B) (hq : ∀ z, Surjective (q z))
    (hi : ∀ p : Off Δ₁, ∃ v : Fin R₁ → (K₁).mod.Raw,
      (∀ i, (K₁).mod.RegAt p.val.val.support (v i)) ∧
      ColumnAt M θ₁ S₁ R₁ p.val.val
        (GramBound.matrix ι₁ u (GramTransition.quotientRead R' a q hq) v) p.val) :
    ∃ φ, (∀ z : X.T.B.Z.ratPt, z.val.support ∉ Δ₁ →
      Good (frames (X.T.B.Z.holLine cxPt D₁⁻¹)) φ z) ∧ BoundedAtEdge Δ₁ D₁⁻¹ φ := by
  have hh := GramBound.subquotient_bounded ι₁ u (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB).ft
    (X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB) (SatKernel.graded_piece_vb_all C₁ hB k₁)
    R' a q hq (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB) hi
  exact ⟨_,hh.2⟩

/-- With an actual lattice and open columns there is no ambient growth
hypothesis at all. The remaining weights concern the restricted lines. -/
theorem plucker_generated_of_normal {B P' : ModSh.{0,0,0} (HolSheaf X.T.B.Z.ratPt)}
    (u : ModSh.Map (X.T.B.Z.π.anHolMap cxPt) N₁ B)
    {k : ℕ} (R' : Higgs.Plucker.GeneralSNC.Descent.System Δ₁ k) (a : P'.Hom R'.bundle)
    (q : P'.Hom B) (hq : ∀ z, Surjective (q z))
    (hi : ∀ p : Off Δ₁, ∃ v : Fin R₁ → (K₁).mod.Raw,
      (∀ i, (K₁).mod.RegAt p.val.val.support (v i)) ∧
      ColumnAt M θ₁ S₁ R₁ p.val.val
        (GramBound.matrix ι₁ u (GramTransition.quotientRead R' a q hq) v) p.val)
    (hp : ∀ s, Set.Nonempty s → Infinite (crossIdeal J₁ s).subscheme →
      ∃ ψ, (∀ y : (onComponent (crossIdeal J₁ s)).ratPt, y.val.support ∉ deeper J₁ s →
        Good (frames ((onComponent (crossIdeal J₁ s)).holLine cxPt
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹))) ψ y) ∧
        NormalOrder (Z := onComponent (crossIdeal J₁ s)) (deeper J₁ s)
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹) ψ) :
    ∃ T : X.T.B.Z.X.Line, ∀ m : ℕ, (T * D₁⁻¹ ^ m).GloballyGenerated := by
  have hd := X.T.B.full_snc
  have hsnc : X.T.B.Z.π.SNC J₁ := X.T.B.μ.over ▸ X.T.B.boundary.hs
  obtain ⟨φ,hg,hb⟩ := A.plucker_weight_bounded hu u R' a q hq hi
  exact generated_of_snc_normal (D := Δ₁) hsnc X.T.B.boundary.support hg
    ((hb.slow hd.isClosed hd.isCartier).normalOrder hd.isClosed) hp

theorem block_of_plucker_normal {B P' : ModSh.{0,0,0} (HolSheaf X.T.B.Z.ratPt)}
    (u : ModSh.Map (X.T.B.Z.π.anHolMap cxPt) N₁ B)
    {k : ℕ} (R' : Higgs.Plucker.GeneralSNC.Descent.System Δ₁ k) (a : P'.Hom R'.bundle)
    (q : P'.Hom B) (hq : ∀ z, Surjective (q z))
    (hi : ∀ p : Off Δ₁, ∃ v : Fin R₁ → (K₁).mod.Raw,
      (∀ i, (K₁).mod.RegAt p.val.val.support (v i)) ∧
      ColumnAt M θ₁ S₁ R₁ p.val.val
        (GramBound.matrix ι₁ u (GramTransition.quotientRead R' a q hq) v) p.val)
    (hp : ∀ s, Set.Nonempty s → Infinite (crossIdeal J₁ s).subscheme →
      ∃ ψ, (∀ y : (onComponent (crossIdeal J₁ s)).ratPt, y.val.support ∉ deeper J₁ s →
        Good (frames ((onComponent (crossIdeal J₁ s)).holLine cxPt
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹))) ψ y) ∧
        NormalOrder (Z := onComponent (crossIdeal J₁ s)) (deeper J₁ s)
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹) ψ) : X.BlockDet := by
  obtain ⟨_,ht⟩ := A.plucker_generated_of_normal hu u R' a q hq hi hp
  exact A.block_of_sat hu (A.sat_of_plucker_columns hu u R' a q hq hi (fixedCollars_of_generated ht Δ₁))

#print axioms gram_det_bounded
#print axioms gram_generated_of_normal
#print axioms gram_collars_of_normal
#print axioms block_of_gram_normal
#print axioms plucker_weight_bounded
#print axioms plucker_generated_of_normal
#print axioms block_of_plucker_normal
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
