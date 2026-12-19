import DengBaseTwist
import DengBigMetric
import DengMetricModification
import DengProlongSection

/-! # Positivity on the original affine window

We use the affineness of the window, not just quasi-projectivity. There are
separate tests by curvature on a corrected line and by decay of an actual
holomorphic section in the original (possibly singular) length. Neither
identifies the marked prolongation in degree `d*k` with a tensor power of
the one in degree `d`.

`BasePower.contact_curvature` works without smooth extension in every
dimension. On curves, `eventual_ample_curve` applies it to comparison metrics
of prescribed curvature. Thus `baseBig_of_curve` only needs `BaseEstimate`
and the dimension condition; it does not require a section or a correction.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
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

namespace WindowCompletion
variable {O : SchFT ℂ} [IsAffine O.X] (W : WindowCompletion O)

theorem affine_range : IsAffineOpen W.j.hom.opensRange := by
  rw [← W.j.hom.image_top_eq_opensRange, W.j.hom.isAffineOpen_iff_of_isOpenImmersion]
  exact isAffineOpen_top _

/-- The *reduced* boundary already has big associated line. -/
theorem big_boundary : Big (boundaryLine W.edge) := by
  have hr := (cuts_boundary W.snc.isCartier).reg
  apply big_of_section hr
  · obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
    exact ⟨p.val.val.support,(isUnit_boundarySection W.snc.isClosed W.snc.isCartier).mpr p.property⟩
  · have e : W.T.X.unitOpen (boundarySection W.edge) = W.j.hom.opensRange := by
      ext x
      exact hr.mem_unitOpen.trans ((isUnit_boundarySection W.snc.isClosed W.snc.isCartier).trans not_not)
    rw [e]; exact W.affine_range

/-- No nefness or smoothness of `A` as a metrized line is assumed. -/
theorem big_of_approx_boundary {A : W.T.X.Line} {m : ℕ} (hm : 0 < m)
    (hp : Approximable (A ^ m / boundaryLine W.edge)) : Big A := by
  have t := hp.big_mul_pow W.big_boundary 1
  rw [pow_one,mul_comm,div_mul_cancel] at t
  exact t.of_pow hm
end WindowCompletion

namespace Deng.MetricCocycle
variable {Y : SchFT ℂ} {D : Set Y.X} {w : Off D → ℝ} {L : HolLine (Off D)}
    {s : (HolSheaf (Off D)).Raw} {A : Y.X.Line}

/-- Order at least one up to arbitrary subpower losses. Only one equation
at each boundary point is needed. -/
def BoundaryOrder (D : Set Y.X) (l : Off D → ℝ) : Prop :=
  ∀ y : Y.ratPt, y.val.support ∈ D → ∃ a : Equation D y,
    Slow (punct D y) (fun p => a.radius p.val) (fun p => l p / a.radius p.val)

private theorem radius_zero (hD : IsClosed D) {y : Y.ratPt} (hd : y.val.support ∈ D)
    (a : Equation D y) : Tendsto (fun p => a.radius p.val) (punct D y) (𝓝 0) := by
  have h := a.holAt_evalFn.continuousAt.tendsto.norm.comp (punct_nhds D y)
  rw [a.evalFn_zero hD hd,norm_zero] at h
  exact h

/-- In an adapted frame the pole of the reciprocal length is strictly below
one. This strict inequality is what forces the extended value to vanish. -/
private theorem coeff_zero (hD : IsClosed D) (hw : ∀ p, 0 < w p)
    (hl : BoundaryOrder D (fun p => ‖vals s p‖ * w p)) {V : Set Y.ratPt}
    {v : (HolSheaf (Off D)).Rawˣ} (hv : Adapted D V (length w v))
    {y : Y.ratPt} (hy : y ∈ V) (hd : y.val.support ∈ D) :
    Tendsto (vals s / vals v.val) (punct D y) (𝓝 0) := by
  obtain ⟨a,ha⟩ := hl y hd
  obtain ⟨α,B,hα,_,hb⟩ := (hv y hy hd a).2
  have hp := (punct_val D y).eventually (a.pos hD)
  have ht := ha.tendsto_weighted_zero (radius_zero hD hd a) hp
    (.of_forall fun p => div_nonneg (mul_nonneg (norm_nonneg _) (hw p).le) (norm_nonneg _))
    (sub_pos.mpr hα)
  have hc := ht.const_mul B
  rw [mul_zero] at hc
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hp,hb] with p hr h
  have hvp := norm_pos_iff.mpr (vals_ne v p)
  have hw' := hw p
  have he : ‖(vals s / vals v.val) p‖ = (length w v p)⁻¹ * (‖vals s p‖ * w p) := by
    rw [Pi.div_apply,norm_div,length]
    field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg _) hw'.le)).trans_eq ?_
  rw [sub_eq_add_neg,Real.rpow_add hr,Real.rpow_one]
  field_simp

private theorem belowPole_of_zero {V : Set Y.ratPt} {c : Off D → ℂ}
    (hc : ∀ p : Off D, p.val ∈ V → HolAt c p)
    (hz : ∀ y ∈ V, y.val.support ∈ D → Tendsto c (punct D y) (𝓝 0)) :
    ExtendCocycle.BelowPole D V c := by
  intro y hy a
  by_cases hd : y.val.support ∈ D
  · refine ⟨0,1,zero_lt_one,zero_lt_one,?_⟩
    have ht := ((hz y hy hd).comp (punctOn_val D y V)).norm
    rw [norm_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with q hq
    rw [neg_zero,Real.rpow_zero,one_mul]
    exact le_of_lt hq
  · let p : Off D := ⟨y,hd⟩
    have ht : Tendsto (fun q : OffOn D V => q.val) (punctOn D y V) (𝓝 p) :=
      tendsto_subtype_rng.mpr ((punct_nhds D y).comp (punctOn_val D y V))
    refine ⟨0,‖c p‖+1,zero_lt_one,by positivity,?_⟩
    filter_upwards [ht.eventually ((hc p hy).continuousAt.norm.eventually (gt_mem_nhds
      (show ‖c p‖ < ‖c p‖ + 1 by linarith)))] with q hq
    rw [neg_zero,Real.rpow_zero,mul_one]
    exact le_of_lt hq

/-- Extend a section in the marked identification and retain the zero values
on the divisor. Continuity is used only for coefficients, never raw values. -/
theorem extend_vanishing (hD : OAI.NumberTheory.Vojta.Geometry.SNC Y.π D)
    (hw : ∀ p, 0 < w p) {g : Off D → ℂ}
    (hg : Presents D L A g (fun V v => Adapted D V (length w v))) (hs : L.Reg s)
    (hl : BoundaryOrder D (fun p => ‖vals s p‖ * w p)) :
    ∃ t, (Y.holLine cxPt A).Reg t ∧ (∀ p : Off D, vals t p.val = vals s p / g p) ∧
      ∀ y : Y.ratPt, y.val.support ∈ D → vals t y = 0 := by
  have ex := ProlongSection.extend hD (Y.holLine cxPt A) (fun p => vals s p / g p) (by
    intro x
    obtain ⟨V,u,v,ho,hx,hu,hv,ha⟩ := hg x
    have hr (p : Off D) (hp : p.val ∈ V) : HolAt (vals s / vals v.val) p :=
      holAt_ratio (hs p) (hv p hp).1
    refine ⟨V,u,vals s / vals v.val,ho,hx,hu,fun p hp => ⟨hr p hp,?_⟩,
      belowPole_of_zero hr (fun _ hy hd => coeff_zero hD.isClosed hw hl ha hy hd)⟩
    rw [Pi.div_apply,(hv p hp).2]
    have := hg.ne p
    have := vals_ne u p.val
    field_simp)
  obtain ⟨t,⟨ht,he⟩,_⟩ := ex
  refine ⟨t,ht,he,fun y hd => ?_⟩
  obtain ⟨V,u,v,ho,hy,hu,hv,ha⟩ := hg y
  have := punctOn_neBot hD.isClosed hD.isCartier ho hy
  have := (punctOn_val D y V).neBot
  have hf := (holAt_ratio (ht y) (hu y hy)).continuousAt.tendsto.comp (punct_nhds D y)
  have hh : Tendsto (vals s / vals v.val) (punct D y) (𝓝 ((vals t / vals u.val) y)) := by
    apply hf.congr'
    filter_upwards [(punct_nhds D y).eventually (ho.eventually_mem hy)] with p hp
    rw [Function.comp_apply,Pi.div_apply,Pi.div_apply,he p,(hv p hp).2,div_div]
  have ez := tendsto_nhds_unique hh (coeff_zero hD.isClosed hw hl ha hy hd)
  rw [Pi.div_apply,div_eq_zero_iff] at ez
  exact ez.resolve_right (vals_ne u y)

/-- Positive order with respect to a local equation of the reduced boundary.
The exponent, equation and constant can all depend on the centre. -/
def PositiveOrder (D : Set Y.X) (l : Off D → ℝ) : Prop :=
  ∀ y : Y.ratPt, y.val.support ∈ D → ∃ (a : Equation D y) (δ C : ℝ), 0 < δ ∧ 0 < C ∧
    ∀ᶠ p in punct D y, l p ≤ C * a.radius p.val ^ δ

private theorem local_order_pow (hD : IsClosed D) {l : Off D → ℝ} (hl : ∀ p, 0 ≤ l p)
    (h : PositiveOrder D l) (y : Y.ratPt) (hy : y.val.support ∈ D) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 y, ∀ k : ℕ, n ≤ k → ∃ a : Equation D z,
      Slow (punct D z) (fun p => a.radius p.val) (fun p => l p ^ k / a.radius p.val) := by
  obtain ⟨a,δ,C,hδ,hC,hb⟩ := h y hy
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  have hδn : 1 ≤ δ * (n : ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hn).le
  have hr := radius_zero hD hy a
  have ht := (hr.rpow_const (p := δ) (.inr hδ.le)).const_mul C
  rw [Real.zero_rpow hδ.ne',mul_zero] at ht
  have he : ∀ᶠ p in punct D y, 0 < a.radius p.val ∧ a.radius p.val ≤ 1 ∧
      l p ≤ 1 ∧ l p ^ n ≤ C ^ n * a.radius p.val := by
    filter_upwards [hb,hr.eventually (gt_mem_nhds zero_lt_one),
      (punct_val D y).eventually (a.pos hD),ht.eventually (gt_mem_nhds zero_lt_one)]
      with p hp hr1 hr0 h1
    refine ⟨hr0,hr1.le,hp.trans h1.le,(pow_le_pow_left₀ (hl p) hp n).trans ?_⟩
    rw [mul_pow,← Real.rpow_mul_natCast hr0.le]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hδn).trans_eq (Real.rpow_one _))
      (pow_nonneg hC.le _)
  have he' : ∀ᶠ z in 𝓝 y, ∀ᶠ p in punct D z, 0 < a.radius p.val ∧ a.radius p.val ≤ 1 ∧
      l p ≤ 1 ∧ l p ^ n ≤ C ^ n * a.radius p.val := by
    simp only [punct,Deng.away,eventually_comap] at he ⊢
    exact eventually_nhds_nhdsWithin.mpr he
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have eg := ((boundaryIdeal D).fg.fgAt y.val.support).eventually_eq
    (fgAt_span_singleton a.regular) a.gen
  have ts : Tendsto (fun z : Y.ratPt => z.val.support) (𝓝 y) (𝓝 y.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto y
  refine ⟨n,?_⟩
  filter_upwards [he',ts.eventually a.regular.eventually,ts.eventually eg] with z hz hreg hgen
  intro k hk
  refine ⟨⟨a.a,hreg,hgen⟩,fun ε hε => ⟨C ^ n,pow_pos hC _,?_⟩⟩
  filter_upwards [hz] with p hp
  obtain ⟨hp0,hp1,hl1,hh⟩ := hp
  have hu := (div_le_iff₀ hp0).mpr ((pow_le_pow_of_le_one (hl p) hl1 hk).trans hh)
  have h1 := Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (neg_nonpos.mpr hε.le)
  rw [Real.rpow_zero] at h1
  exact hu.trans (le_mul_of_one_le_right (pow_nonneg hC.le _) h1)

attribute [local instance] IsProjective.isProper in
/-- Compactness uniformizes the *integer power*, not the local estimates. -/
theorem PositiveOrder.eventually_boundaryOrder [IsProjective Y.π] (hD : IsClosed D)
    {l : Off D → ℝ} (hl : ∀ p, 0 ≤ l p) (h : PositiveOrder D l) :
    ∀ᶠ k : ℕ in atTop, BoundaryOrder D (fun p => l p ^ k) := by
  classical
  let Z := {y : Y.ratPt | y.val.support ∈ D}
  have hc : IsCompact Z := (hD.preimage
    (show Continuous (fun z : Y.ratPt => z.val.support) from
      Scheme.pt.continuous_support.comp continuous_subtype_val)).isCompact
  let U (n : ℕ) := {z : Y.ratPt | ∀ k : ℕ, n ≤ k → ∃ a : Equation D z,
    Slow (punct D z) (fun p => a.radius p.val) (fun p => l p ^ k / a.radius p.val)}
  have hu (y : Y.ratPt) : ∃ n, y ∈ Z → U n ∈ 𝓝 y := by
    by_cases hy : y ∈ Z
    · obtain ⟨n,hn⟩ := local_order_pow hD hl h y hy
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun hz => (hy hz).elim⟩
  choose n hn using hu
  obtain ⟨t,_,ht⟩ := hc.elim_nhds_subcover (fun y => U (n y)) hn
  filter_upwards [eventually_ge_atTop (t.sup n)] with k hk
  intro y hy
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (ht hy)
  obtain ⟨hz,hu⟩ := Set.mem_iUnion.mp hz
  exact hu k ((Finset.le_sup hz).trans hk)
end Deng.MetricCocycle

namespace WindowCompletion
variable {O : SchFT ℂ} [IsAffine O.X] (W : WindowCompletion O)

/-- The zero values at complex boundary points force the algebraic unit open
to lie inside the affine window. Its intersection with that window is affine. -/
theorem big_of_vanishing {A : W.T.X.Line} {t : (HolSheaf W.T.ratPt).Raw}
    (ht : (W.T.holLine cxPt A).Reg t) {x : W.T.ratPt} (hx : vals t x ≠ 0)
    (hz : ∀ y : W.T.ratPt, y.val.support ∈ W.edge → vals t y = 0) : Big A := by
  obtain ⟨u,hu,e⟩ := ProlongSection.descend A t ht
  have ev (p : W.T.ratPt) : vals t p ≠ 0 ↔ IsUnit (u p.val.support) := by
    rw [← e,vals_hol W.T cxPt u p,p.val.eval_ne_zero_iff]
  apply big_of_section hu ⟨x.val.support,(ev x).mp hx⟩
  have sub : W.T.X.unitOpen u ≤ W.j.hom.opensRange := by
    intro z hzu
    by_contra hn
    obtain ⟨p,hp,hm⟩ := SFT.exists_ratPt_mem (X := W.T)
      (Z := W.edge ∩ (W.T.X.unitOpen u : Set W.T.X)) ⟨z,hn,hzu⟩
      (W.snc.isClosed.isLocallyClosed.inter (W.T.X.unitOpen u).isOpen.isLocallyClosed)
    exact (ev p).mpr (hu.mem_unitOpen.mp hm) (hz p hp)
  have ha := hu.isAffineOpen_inf W.affine_range
  rwa [inf_eq_right.mpr sub] at ha

/-- A test on the open holomorphic line and its length, without a smooth
metric on the compactification. -/
theorem big_of_boundaryOrder {A : W.T.X.Line} {L : HolLine (Off W.edge)}
    {w : Off W.edge → ℝ} (hw : ∀ p, 0 < w p) (ha : Prolongs W.edge L w A)
    {s : (HolSheaf (Off W.edge)).Raw} (hs : L.Reg s) {p : Off W.edge} (hp : vals s p ≠ 0)
    (hl : BoundaryOrder W.edge (fun p => ‖vals s p‖ * w p)) : Big A := by
  obtain ⟨g,hg⟩ := ha
  obtain ⟨t,ht,he,hz⟩ := extend_vanishing W.snc hw hg hs hl
  exact W.big_of_vanishing ht (x := p.val) (by rw [he]; exact div_ne_zero hp (hg.ne p)) hz
end WindowCompletion
namespace SelectedFrame.GriffithsPatch
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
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
local notation "Ω" => Off W.edge
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement

/-- Decay is measured on the actual determinant line in the fixed raw gauge.
It suffices in any one positive degree, even if the order is not uniform. -/
theorem baseBig_of_positiveOrder (hg : BaseEstimate h W) {d : ℕ} (hd : 0 < d)
    {s : (HolSheaf Ω).Raw} (hs : ((baseCocycle h W).line ^ d).Reg s)
    {p : Ω} (hp : vals s p ≠ 0)
    (hl : PositiveOrder W.edge (fun q => ‖vals s q‖ * baseWeight h W q ^ d)) : BaseBig h W := by
  obtain ⟨N,hN,_,_⟩ := baseFamily h W hg
  have hn (q : Ω) : 0 ≤ ‖vals s q‖ * baseWeight h W q ^ d :=
    mul_nonneg (norm_nonneg _) (pow_pos (baseWeight_pos h W q) d).le
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (hl.eventually_boundaryOrder W.snc.isClosed hn)).exists
  refine ⟨d*k,N (d*k),Nat.mul_pos hd hk,hN _,?_⟩
  apply W.big_of_boundaryOrder (w := baseWeight h W ^ (d*k))
    (fun q => pow_pos (baseWeight_pos h W q) _) (hN (d*k)) (s := s ^ k) _ (p := p)
  · rw [map_pow,Pi.pow_apply]; exact pow_ne_zero k hp
  · simpa only [map_pow,Pi.pow_apply,norm_pow,mul_pow,pow_mul] using hk'
  · rw [pow_mul]; exact hs.pow k

/-- A comparison line needs only upper (subpower) bounds. Its reciprocal
length need not satisfy the estimates defining a marked prolongation. -/
def UpperModel (d : ℕ) (B : W.T.X.Line) : Prop :=
  ∃ g, Presents W.edge ((baseCocycle h W).line ^ d) B g
    (fun U v => Upper W.edge U (MetricCocycle.length (baseWeight h W ^ d) v))

theorem BasePower.upperModel {d : ℕ} {A : W.T.X.Line} (ha : BasePower h W d A) :
    UpperModel h W d A := by
  obtain ⟨g,hg⟩ := ha
  refine ⟨g,fun x => ?_⟩
  obtain ⟨U,u,v,ho,hx,hu,hv,he⟩ := hg x
  exact ⟨U,u,v,ho,hx,hu,hv,fun y hy hd a => (he y hy hd a).1⟩

theorem UpperModel.eff {d : ℕ} {A B : W.T.X.Line} (hb : UpperModel h W d B)
    (ha : BasePower h W d A) : Eff (A / B) := by
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  obtain ⟨g,hg⟩ := hb
  obtain ⟨f,hf⟩ := ha
  exact Presents.eff W.snc (fun p => pow_pos (baseWeight_pos h W p) d) p hg hf

private theorem transfer (hg : BaseEstimate h W) {d : ℕ} (hd : 0 < d) {B : W.T.X.Line}
    (hb : UpperModel h W d B) (ht : Big B) : BaseBig h W := by
  obtain ⟨N,hN,_,_⟩ := baseFamily h W hg
  have t := ht.mul_eff (hb.eff h W (hN d))
  rw [mul_comm,div_mul_cancel] at t
  exact ⟨d,N d,hd,hN d,t⟩

/-- A metric up to holomorphic isomorphism on the boundary-corrected power.
In the marked case no estimate in other degrees is required. -/
theorem baseBig_of_weak {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {A : W.T.X.Line}
    (ha : BasePower h W d A) {C : HolLine W.T.ratPt} {ω : KForm W.T.ratPt}
    (e : (W.T.holLine cxPt (A ^ m / boundaryLine W.edge)).Isomorphic C)
    (hw : Weak C ω) : BaseBig h W :=
  ⟨d,A,hd,ha,W.big_of_approx_boundary hm (AnalyticLine.approximable_of_iso_weak W.T e hw)⟩

/-- Only a metric upstairs is needed, and even there it is on a line below
a positive power of the corrected pullback, up to rational effectivity. -/
theorem baseBig_of_modified_weak (hg : BaseEstimate h W) {d m t : ℕ} (hd : 0 < d)
    {B : W.T.X.Line} (hb : UpperModel h W d B) (hm : 0 < m)
    (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    {q : Y.X ⟶ W.T.X} [IsProper q] (hq : Birat q) (ht : 0 < t)
    {C : Y.X.Line} (he : QEff (q.lineMap (B ^ m / boundaryLine W.edge) ^ t / C))
    {ω : KForm Y.ratPt} (hw : Weak (Y.holLine cxPt C) ω) : BaseBig h W :=
  transfer h W hg hd hb (W.big_of_approx_boundary hm
    (approximable_of_modified_power W.T Y cxPt hq ht he hw))

/-! ## Curvature of the actual marked Griffiths length

The extension hypothesis below is smoothness *as a line metric* with the
specified length on the open set. It imposes no sign on the curvature.
We transport a graph frame through the marking before taking derivatives.
-/
open ImmersedMetric Q478.Twelve.PolarizedDifferential
open scoped ContDiff
section Computation
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]

private theorem diagonal_chern {n : ℕ} {e : Analytic.Chart Y (Cn n)} {z : Cn n}
    {U : TopologicalSpace.Opens Y} {u : Form Y U} {η : Form Y}
    (hz : z ∈ e.target) (hx : e.symm z ∈ U) (hu : u.HasDeg 0)
    (he : ddbar u = Form.restr le_top η) (v : Cn n) :
    flat (η.eval e.symm z) v v = chernEval (u.value ∘ e.symm) z v (Complex.I • v) := by
  have ht : Tests U e.symm z := ⟨(e.symm_regAt hz).smoothAt,hx⟩
  rw [← Form.eval_restr (β := η) (le := le_top) ht,← he]
  have hd := Form.del_add_dbar (Form.dbar u)
  rw [Form.dbar_dbar,add_zero] at hd
  have hf (w : Fin 1 → Cn n) :
      (fun y => Analytic.Ext.eval w ((Form.dbar u).eval e.symm y)) =ᶠ[𝓝 z]
      fun y => Wirtinger.minus (fderiv ℝ (u.value ∘ e.symm) y) (w 0) := by
    filter_upwards [ht.eventually,(e.symm_regAt hz).eventually] with y hy hy'
    rw [← hu.ofFun_value,Form.eval_dbar_ofFun hy' hy,Analytic.Ext.eval_ι,hu.ofFun_value]
  rw [ddbar,hd,Form.eval_smul,Form.eval_d _ ht,flat_apply,map_smul,smul_eq_mul,
    Analytic.Ext.eval_d ((Form.dbar u).smoothAt_eval ht).differentiableAt,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul,neg_one_mul,
    (hf _).fderiv_eq,← sub_eq_add_neg]
  rfl

/-- In OAI's normalization, a scalar Levi limit in a potential gives the
real diagonal of its curvature divided by π. Only a germ is needed. -/
private theorem diagonal_of_germ {n : ℕ} {e : Analytic.Chart Y (Cn n)} {z : Cn n}
    {U : TopologicalSpace.Opens Y} {u : Form Y U} {η : Form Y}
    (hz : z ∈ e.target) (hx : e.symm z ∈ U) (hu : u.HasDeg 0)
    (he : ddbar u = Form.restr le_top η) {a : Cn n → ℝ}
    (ha : u.value ∘ e.symm =ᶠ[𝓝 z] fun y => (a y : ℂ)) (v : Cn n) {b : ℝ}
    (hl : Tendsto (leviQuotient (fun t : ℂ => a (z + t • v))) (𝓝[≠] 0) (𝓝 b)) :
    flat (η.eval e.symm z) v v = (↑(b / Real.pi) : ℂ) := by
  have ht : Tests U e.symm z := ⟨(e.symm_regAt hz).smoothAt,hx⟩
  have hs : ContDiffAt ℝ ∞ (u.value ∘ e.symm) z :=
    ((u.smoothOn_value hx).comp ht.smoothAt).contDiffAt
  have h₂ : ContDiffAt ℝ 2 a z := by
    apply ((Complex.reCLM.contDiff.contDiffAt.comp z hs).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).congr_of_eventuallyEq
    filter_upwards [ha] with y hy
    simp only [Function.comp_apply,Complex.reCLM_apply] at *
    rw [hy,Complex.ofReal_re]
  rw [diagonal_chern hz hx hu he,chernEval_congr ha,chernEval_of_levi_limit h₂ v hl]

section RealTrace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℝ} {x : E}

/-- The real two-axis trace with the normalization of `ddbar`. -/
private def traceDir (a : E → ℝ) (z v : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ a) z v v +
    fderiv ℝ (fderiv ℝ a) z (Complex.I • v) (Complex.I • v)) / 4 / Real.pi

private theorem continuous_traceDir (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContinuousAt (fun z => traceDir f z v) x := by
  have h := ((hf.fderiv_right (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hd (w : E) : ContinuousAt (fun z => fderiv ℝ (fderiv ℝ f) z w w) x :=
    (h.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact (((hd v).add (hd (Complex.I • v))).div_const _).div_const _

/-- At a contact point, compare real central differences before passing to
second derivatives. The multiplier `r` need not be constant across tests. -/
private theorem trace_le_at_max {g : E → ℝ} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hm : IsLocalMax (fun y => r * f y - g y) x) (v : E) :
    r * traceDir f x v ≤ traceDir g x v := by
  have cmp (w : E) : r * fderiv ℝ (fderiv ℝ f) x w w ≤ fderiv ℝ (fderiv ℝ g) x w w := by
    have ht (u : E) : Tendsto (fun t : ℝ => x + t • u) (𝓝[≠] 0) (𝓝 x) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (h.smul_const u).const_add x
    apply le_of_tendsto_of_tendsto ((centralDifference_limit hf w).const_mul r)
      (centralDifference_limit hg w)
    filter_upwards [(ht w).eventually hm,(ht (-w)).eventually hm] with t hp hn
    rw [smul_neg,← neg_smul] at hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  unfold traceDir
  rw [← mul_div_assoc,← mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (add_le_add (cmp _) (cmp _)) (by norm_num)) Real.pi_pos.le

-- Local version of the private Wirtinger computation in HiggsPluckerFrame;
-- the comparison potential here does not come with a specified Levi limit.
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

private theorem real_diagonal (hf : ContDiffAt ℝ 2 f x) (v : E) :
    chernEval (fun z => (f z : ℂ)) x v (Complex.I • v) = ↑(traceDir f x v) := by
  unfold traceDir
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [chernEval, deriv_minus_real hf, deriv_minus_real hf,
    hs v (Complex.I • v), smul_smul,
    Complex.I_mul_I, neg_one_smul, map_neg]
  push_cast
  rw [show (Complex.I / (2 * Real.pi : ℂ)) = Complex.I * (2 * Real.pi : ℂ)⁻¹ by ring]
  generalize fderiv ℝ (fderiv ℝ f) x = H
  field_simp [Real.pi_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

end RealTrace

private theorem semipositive_of_dense_strict {η : Form Y} (hc : Curvature η)
    (hη : Dense {y | StrictAt η y}) : Semipositive η := by
  intro n e z hz v hv
  have ht : Tests ⊤ e.symm z := ⟨(e.symm_regAt hz).smoothAt,trivial⟩
  have hs : ContinuousAt (fun y => (flat (η.eval e.symm y) v v).re) z := by
    simp only [flat_apply]
    exact Complex.continuous_re.continuousAt.comp
      ((Analytic.Ext.eval ![v,Kahler.J v]).continuous_of_finiteDimensional.continuousAt.comp
        (η.smoothAt_eval ht).continuousAt)
  have hf : ∃ᶠ y in 𝓝 z, StrictAt η (e.symm y) := by
    have he : Filter.map e.symm (𝓝 z) = 𝓝 (e.symm z) := e.symm.map_nhds_eq hz
    have hd := mem_closure_iff_frequently.mp (hη (e.symm z))
    rwa [← he,frequently_map] at hd
  apply ge_of_tendsto_of_frequently hs.tendsto
  exact (hf.and_eventually (e.open_target.eventually_mem hz)).mono fun _ hy =>
    (posCone_of (hy.1.positive hc e hy.2) v hv).le
end Computation

/-- An extension in the given marking, without any curvature inequalities.
The raw weight `φ` is a negative logarithm of *squared* length. -/
def SmoothMarked (d : ℕ) (A : W.T.X.Line) (η : Form W.T.ratPt) : Prop :=
  ∃ (g : Ω → ℂ) (φ : W.T.ratPt → ℝ),
    Presents W.edge ((baseCocycle h W).line ^ d) A g (fun _ _ => True) ∧
    (frames (W.T.holLine cxPt A)).Represents φ η ∧
    ∀ p : Ω, φ p.val = -Real.log ((‖g p‖ * baseWeight h W p ^ d) ^ 2)

private theorem log_shift {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    -Real.log ((x * y) ^ 2) - Real.log ((z / x) ^ 2) = -Real.log ((z * y) ^ 2) := by
  rw [Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul hx.ne' hy.ne',
    Real.log_div hz.ne' hx.ne',Real.log_mul hz.ne' hy.ne']
  ring

private theorem weight_frame {d : ℕ} {g : Ω → ℂ} {φ : W.T.ratPt → ℝ}
    (hg : ∀ p, g p ≠ 0) (hw : ∀ p : Ω, φ p.val = -Real.log ((‖g p‖ * baseWeight h W p ^ d) ^ 2))
    {I : 𝓘} {x : P.O.ratPt} (hi : x ∈ I.domain h) :
    φ (W.j.pt x) - lns (vals ((baseCocycle h W).frame I).val (W.embed x) ^ d / g (W.embed x)) =
      (d : ℝ) * -Real.log (I.metric h x) := by
  let p := W.embed x
  let v := (baseCocycle h W).frame I
  have he : I.metric h x = (‖vals v.val p‖ * baseWeight h W p) ^ 2 := by
    have hm := baseWeight_sq h W I p (by
      change W.inside (W.embed x) ∈ I.domain h; rwa [W.inside_embed])
    simpa only [baseMetric,p,W.inside_embed,MetricCocycle.length] using hm
  change φ p.val - Real.log (‖vals v.val p ^ d / g p‖ ^ 2) = _
  rw [hw p,norm_div,norm_pow,log_shift (norm_pos_iff.mpr (hg p))
    (pow_pos (baseWeight_pos h W p) d) (pow_pos (norm_pos_iff.mpr (vals_ne v p)) d),
    ← mul_pow,pow_right_comm,← he,Real.log_pow,mul_neg]

variable {d : ℕ} {A : W.T.X.Line} {η : Form W.T.ratPt}

/-- The marking allows us to use the actual graph frame in the local
potential. In particular the raw marking factor need not be holomorphic. -/
private theorem graph_potential (hM : SmoothMarked h W d A η)
    {x : P.O.ratPt} {I : 𝓘} (hi : x ∈ I.domain h)
    (j : Analytic.Chart P.O.ratPt W.T.ratPt) (hj : x ∈ j.source) (ej : ⇑j = W.j.pt) :
    ∃ (U : TopologicalSpace.Opens W.T.ratPt) (u : Form W.T.ratPt U),
      j x ∈ U ∧ u.HasDeg 0 ∧ ddbar u = Form.restr le_top η ∧
      ∀ y ∈ U, u.value y = ↑((d : ℝ) * -Real.log (I.metric h (j.symm y))) := by
  obtain ⟨g,φ,hg,hm,hw⟩ := hM
  obtain ⟨V,u,v,ho,hx,hu,hv,-⟩ := hg (j x)
  let U : TopologicalSpace.Opens W.T.ratPt :=
    ⟨V ∩ (j.target ∩ j.symm ⁻¹' I.domain h),ho.inter
      (j.symm.continuousOn.isOpen_inter_preimage j.open_target (I.isOpen_domain h))⟩
  have em (y : W.T.ratPt) (hy : y ∈ U) : (W.embed (j.symm y)).val = y := by
    change W.j.pt (j.symm y) = y
    rw [← ej]; exact j.right_inv hy.2.1
  let r := (baseCocycle h W).frame I
  let q := fun y : W.T.ratPt => W.embed (j.symm y)
  let a := fun y => vals r.val (q y) ^ d / g (q y)
  have hv' (y : W.T.ratPt) (hy : y ∈ U) : (q y).val ∈ V := by
    change (W.embed _).val ∈ V
    rw [em y hy]; exact hy.1
  have hrat : HolOn (vals u.val / a) U := by
    intro y hy
    have hq : HolAt q y := regAt_subtype.mpr
      ((W.j.regAt_pt _).comp (j.symm_regAt hy.2.1))
    have hr : (q y) ∈ (baseCocycle h W).domain I := by
      change W.inside (W.embed (j.symm y)) ∈ I.domain h
      rw [W.inside_embed]; exact hy.2.2
    have huv := holAt_ratio (hv (q y) (hv' y hy)).1
      (show ((baseCocycle h W).line ^ d).RegAt (q y) (r ^ d : (HolSheaf Ω).Rawˣ) from
        ((baseCocycle h W).regular hr).pow d)
    apply (huv.comp hq).congr
    filter_upwards [U.isOpen.eventually_mem hy] with z hz
    change (vals v.val / vals (r ^ d : (HolSheaf Ω).Rawˣ).val) (q z) =
      vals u.val z / (vals r.val (q z) ^ d / g (q z))
    have eq : (q z).val = z := em z hz
    rw [Pi.div_apply,(hv (q z) (hv' z hz)).2,eq,Units.val_pow_eq_pow_val,map_pow,
      Pi.pow_apply,div_div_eq_mul_div,mul_comm]
  obtain ⟨t,ht,et⟩ := hm.local_on (U := U) (f := vals u.val)
    (fun y hy => ⟨u,hu y hy.1,rfl⟩)
  obtain ⟨w,hw',ew⟩ := ht.change_frame (fun _ _ => vals_ne _ _)
    (fun y _ => div_ne_zero (pow_ne_zero _ (vals_ne r (q y))) (hg.ne _)) hrat
  refine ⟨U,w,⟨hx,j.map_source hj,?_⟩,hw'.deg,ew.trans et,fun y hy => ?_⟩
  · change j.symm (j x) ∈ I.domain h
    rwa [j.left_inv hj]
  · have e := weight_frame h W hg.ne hw (I := I) (x := j.symm y) hy.2.2
    rw [← ej,j.right_inv hy.2.1] at e
    rw [hw'.eq y hy]; exact congrArg Complex.ofReal e

/-- At every regular period point we get strict positivity, by evaluating
`ddbar` in the chart coming from the original affine window. -/
theorem SmoothMarked.strictAt (hM : SmoothMarked h W d A η) (hd : 0 < d)
    {x : P.O.ratPt} (hr : ImmersedMetric.Regular (levi F P.wholeRefinement h x)) :
    StrictAt η (W.j.pt x) := by
  obtain ⟨j,hj,ej,-⟩ := (W.j.holIsoAt_pt x).exists_chart_subset Filter.univ_mem
  obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
  obtain ⟨U,u,hx,hu,he,ha⟩ := graph_potential h W hM hi j hj ej
  obtain ⟨n,c,hc⟩ := CManifold.exists_dim x
  let e := j.symm.trans c
  rw [← ej]
  have hje : j x ∈ e.source := ⟨j.map_source hj,show j.symm (j x) ∈ c.source by rwa [j.left_inv hj]⟩
  refine ⟨n,e,hje,?_⟩
  change PosCone (η.eval e.symm (c (j.symm (j x))))
  rw [j.left_inv hj]
  have hz : c x ∈ e.target := ⟨c.map_source hc,show c.symm (c x) ∈ j.source by rwa [c.left_inv hc]⟩
  have hp : e.symm (c x) ∈ U := by
    change j (c.symm (c x)) ∈ U; rwa [c.left_inv hc]
  let a := fun y => (d : ℝ) * -Real.log (I.metric h (c.symm y))
  have hval : u.value ∘ e.symm =ᶠ[𝓝 (c x)] fun y => (a y : ℂ) := by
    filter_upwards [(e.symm_regAt hz).continuousAt.eventually (U.isOpen.eventually_mem hp),
      e.open_target.eventually_mem hz] with y hy hy'
    rw [Function.comp_apply,ha _ hy]
    change (↑((d : ℝ) * -Real.log (I.metric h (j.symm (j (c.symm y))))) : ℂ) = _
    rw [j.left_inv (show c.symm y ∈ j.source from hy'.2)]
  intro v hv
  let t := dHol c.symm (c x) ((tgModel (c x)).symm v)
  have hl := I.metric_levi_limit h c (c.map_source hc) (by rwa [c.left_inv hc]) v
  have ht : t ≠ 0 := by
    have hinj := (c.symm.holIsoAt (c.map_source hc)).bijective_dHol.1.comp
      (tgModel (c x)).symm.injective
    exact fun e => hv (hinj (by simpa only [Function.comp_apply,map_zero] using e))
  have hr' : ImmersedMetric.Regular (levi F P.wholeRefinement h (c.symm (c x))) := by
    rwa [c.left_inv hc]
  have hlim : Tendsto (leviQuotient (fun s : ℂ => a (c x + s • v))) (𝓝[≠] 0)
      (𝓝 ((d : ℝ) * (levi F P.wholeRefinement h (c.symm (c x)) t t).re)) := by
    apply (hl.const_mul (d : ℝ)).congr
    intro s
    simp only [a,leviQuotient]
    ring
  rw [diagonal_of_germ hz hp hu he hval v hlim,Complex.ofReal_re]
  exact div_pos (mul_pos (by exact_mod_cast hd) (hr'.pos t ht)) Real.pi_pos

/-- Smoothness in this marking already forces the two estimates for the
prolongation; no `BaseEstimate` in other degrees is needed. -/
theorem SmoothMarked.basePower (hM : SmoothMarked h W d A η) : BasePower h W d A := by
  obtain ⟨g,φ,hg,hm,hw⟩ := hM
  refine ⟨g,fun x => ?_⟩
  obtain ⟨V,u,v,ho,hx,hu,hv,-⟩ := hg x
  refine ⟨V,u,v,ho,hx,hu,hv,fun y hy hd a => ?_⟩
  obtain ⟨U,ξ,hy',_,he,_⟩ := hm y _ ⟨u,hu y hy,rfl⟩
  let l := MetricCocycle.length (baseWeight h W ^ d) v
  have ht := (Complex.continuous_re.continuousAt.comp
    (ξ.smoothOn_value hy').continuousAt).tendsto.neg.comp (punct_nhds W.edge y)
  have hl : Tendsto (fun p => Real.log (l p ^ 2)) (punct W.edge y) (𝓝 (-(ξ.value y).re)) := by
    apply ht.congr'
    filter_upwards [(punct_nhds W.edge y).eventually (ho.eventually_mem hy),
      (punct_nhds W.edge y).eventually (U.isOpen.eventually_mem hy')] with p hp hp'
    change -(ξ.value p.val).re = _
    rw [he p.val hp',Complex.ofReal_re,hw p]
    dsimp only [l,MetricCocycle.length,Pi.pow_apply]
    have hg' := norm_pos_iff.mpr (hg.ne p)
    have hu' := norm_pos_iff.mpr (vals_ne u p.val)
    have hw' := baseWeight_pos h W p
    rw [(hv p hp).2,norm_mul,mul_right_comm,mul_pow (‖g p‖ * _),
      Real.log_mul (by positivity) (by positivity)]
    ring
  let c := Real.sqrt (Real.exp (-(ξ.value y).re))
  have hc : 0 < c := Real.sqrt_pos.mpr (Real.exp_pos _)
  have tl : Tendsto l (punct W.edge y) (𝓝 c) := by
    apply hl.rexp.sqrt.congr
    intro p
    have hp : 0 < l p := mul_pos (norm_pos_iff.mpr (vals_ne v p)) (pow_pos (baseWeight_pos h W p) d)
    rw [Real.exp_log (pow_pos hp 2),Real.sqrt_sq hp.le]
  constructor
  · intro ε hε
    refine ⟨c+1,by positivity,?_⟩
    filter_upwards [tl.eventually (gt_mem_nhds (show c < c+1 by linarith)),
      (MetricCocycle.radius_zero W.snc.isClosed hd a).eventually (gt_mem_nhds zero_lt_one),
      (punct_val _ _).eventually (a.pos W.snc.isClosed)] with p hp hr hp'
    have h1 := Real.rpow_le_rpow_of_exponent_ge hp' hr.le (neg_nonpos.mpr hε.le)
    rw [Real.rpow_zero] at h1
    exact hp.le.trans (le_mul_of_one_le_right (by positivity) h1)
  · refine ⟨0,c⁻¹+1,zero_lt_one,by positivity,?_⟩
    filter_upwards [(tl.inv₀ hc.ne').eventually
      (gt_mem_nhds (show c⁻¹ < c⁻¹+1 by linarith))] with p hp
    rw [neg_zero,Real.rpow_zero,mul_one]; exact hp.le

/-- The regular period points are dense in the compactification itself. -/
theorem regular_base_dense : Dense ((W.j.pt : P.O.ratPt → W.T.ratPt) ''
    {x | ImmersedMetric.Regular (levi F P.wholeRefinement h x)}) := by
  have hd : DenseRange (W.j.pt : P.O.ratPt → W.T.ratPt) := by
    have he : Dense W.edgeᶜ := by rw [WindowCompletion.edge,compl_compl]; exact W.dense
    apply (W.T.dense_complex_pt_open cxPt W.snc.isClosed.isOpen_compl he).mono
    exact fun y hy => (W.j.mem_range_analytic_pt y).mpr (not_not.mp hy)
  exact hd.dense_image (W.j.continuous_pt _) (levi_regular_open_dense F P.wholeRefinement h).2

theorem SmoothMarked.dense_strict (hM : SmoothMarked h W d A η) (hd : 0 < d) :
    Dense {x | StrictAt η x} := by
  apply (regular_base_dense h W).mono
  rintro _ ⟨x,hr,rfl⟩
  exact hM.strictAt h W hd hr

theorem SmoothMarked.hasMetric (hM : SmoothMarked h W d A η) :
    (frames (W.T.holLine cxPt A)).HasMetric η := by
  obtain ⟨_,φ,_,hm,_⟩ := hM
  exact ⟨φ,hm⟩

/-- Semipositivity across the boundary follows by continuity; it is not
part of the extension hypothesis. -/
theorem SmoothMarked.semipositive (hM : SmoothMarked h W d A η) (hd : 0 < d) :
    Semipositive η := semipositive_of_dense_strict (hM.hasMetric h W).choose_spec.curvature
      (hM.dense_strict h W hd)

theorem SmoothMarked.approximable (hM : SmoothMarked h W d A η) (hd : 0 < d) :
    Approximable A := approximable_of_semipositive W.T cxPt (hM.hasMetric h W)
      (hM.semipositive h W hd)

/-- In dimension one there is no further positivity or critical-set assumption. -/
theorem baseBig_of_smooth_curve (hd : 0 < d) (hM : SmoothMarked h W d A η)
    {x : W.T.ratPt} (hx : cdim x = 1) : BaseBig h W := by
  let : PreconnectedSpace W.T.ratPt := (W.T.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := W.T.ratPt))).mpr cdim_eventually
  have : Nonempty W.T.ratPt := ⟨x⟩
  obtain ⟨y,hy⟩ := (hM.dense_strict h W hd).nonempty
  exact ⟨d,A,hd,hM.basePower h W,big_of_strictAt_curve W.T cxPt (hM.hasMetric h W)
    (hM.semipositive h W hd) hy ((loc.apply_eq_of_preconnectedSpace y x).trans hx)⟩

/-- In arbitrary dimension the possible bad set is the boundary together
with the image of the critical locus of the period map on the window. -/
def exceptional : Set W.T.ratPt := ((W.j.pt : P.O.ratPt → W.T.ratPt) ''
    {x | ImmersedMetric.Regular (levi F P.wholeRefinement h x)})ᶜ

theorem baseBig_of_smooth_thin (hd : 0 < d) (hM : SmoothMarked h W d A η)
    (he : IsTotallyDisconnected (exceptional h W)) : BaseBig h W := by
  refine ⟨d,A,hd,hM.basePower h W,big_of_totallyDisconnected W.T cxPt
    (hM.hasMetric h W) (hM.semipositive h W hd) ?_⟩
  intro T ht hp
  apply he T _ hp
  intro x hx
  rintro ⟨z,hz,rfl⟩
  exact ht hx (hM.strictAt h W hd hz)

/-- A rationally effective correction need only have the indicated sign on
null directions at exceptional points, not on the whole compactification. -/
theorem baseBig_of_smooth_correction (hd : 0 < d) (hM : SmoothMarked h W d A η)
    {E : W.T.X.Line} (he : QEff E) {ζ : Form W.T.ratPt}
    (hm : (frames (W.T.holLine cxPt E)).HasMetric ζ)
    (hc : ∀ x ∈ exceptional h W, PositiveOnNullAt η (-ζ) x) : BaseBig h W := by
  refine ⟨d,A,hd,hM.basePower h W,big_of_positiveOnNull W.T cxPt (.refl _)
    (hM.hasMetric h W) (hM.semipositive h W hd) he hm ?_⟩
  intro x
  by_cases hx : x ∈ exceptional h W
  · exact hc x hx
  obtain ⟨y,hy,rfl⟩ := not_not.mp hx
  exact (hM.strictAt h W hd hy).onNull _


/-! ## A maximum principle for the singular marking

On curves we use an unrelated smooth comparison metric, *not* a smooth
extension of the Griffiths metric. One reduced boundary twist pays for all
rounded residues, regardless of tensor degree. The same comparison also
works in higher dimension when a test metric with the indicated curvature
is available.
-/
section CurveTest
open TopologicalSpace Analytic.Form
open scoped ComplexOrder
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
  [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] {ξ : Form Y}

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

/-- In dimension one the Lefschetz lowering operator takes a harmonic top
form to a closed zero-form, hence to a constant. -/
private theorem projection_curve (hd : PureDim Y 1) (τ : KForm Y) (x : Y)
    (c : Curvature ξ) : ∃ a : ℂ, τ.P ξ = a • τ.form := by
  have h2 : (τ.P ξ).HasDeg 2 := τ.P_deg c.type.deg
  have h0 : (τ.Λ (τ.P ξ)).HasDeg 0 := τ.Λ_deg h2
  have hc : Form.d (τ.Λ (τ.P ξ)) = 0 := by
    apply τ.d_harmonic
    rw [τ.mem_harmonic, τ.lap_Λ hd, τ.mem_harmonic.mp (τ.P_mem _), map_zero]
  have htop : τ.L (τ.P ξ) = 0 := by
    rw [τ.L_apply]
    exact (τ.type.deg.mul h2).eq_zero_of_dim fun y _ => ⟨1,hd y,by decide⟩
  have hH := (τ.H_eq hd).mpr h2
  change τ.L (τ.Λ (τ.P ξ)) - τ.Λ (τ.L (τ.P ξ)) = _ at hH
  rw [htop,map_zero,sub_zero,constant_of_closed x h0 hc,map_smul,τ.L_apply,mul_one] at hH
  norm_num at hH
  exact ⟨_,hH.symm⟩

private theorem prescribe (hd : PureDim Y 1) (τ : KForm Y) (x : Y)
    {M : HolLine Y} (hm : (frames M).HasMetric ξ) {ζ : Form Y} (hc : Curvature ζ)
    (he : (manifoldIntegral ξ).re = (manifoldIntegral ζ).re) : (frames M).HasMetric ζ := by
  have c := hc.sub hm.choose_spec.curvature
  have hz : manifoldIntegral (ζ - ξ) = 0 := by
    rw [← Complex.conj_eq_iff_re.mp (show (starRingEnd ℂ) (manifoldIntegral (ζ - ξ)) = _ by
      rw [← manifoldIntegral_bar,c.real]),map_sub,Complex.sub_re,he,sub_self,Complex.ofReal_zero]
  have hτ : 0 < manifoldIntegral τ.form := by
    have s := strict_kform τ
    obtain ⟨n,e,hx⟩ := CManifold.exists_dim x
    have p : Semipositive τ.form := fun _ g z hz v hv => (posCone_of (s g z hz) v hv).le
    simpa only [pow_one] using integral_pow_pos_of_strictAt hd τ (curvature_kform τ) p
      (x := x) ⟨n,e,hx,posCone_of (s e _ (e.map_source hx))⟩
  obtain ⟨a,ha⟩ := projection_curve hd τ x c
  have eq := τ.d_K_closed c.closed
  rw [ha] at eq
  have ev := manifoldIntegral_stokes (τ.K (ζ - ξ))
  rw [eq,map_sub,hz,map_smul,smul_eq_mul,zero_sub,neg_eq_zero,mul_eq_zero] at ev
  rw [ev.resolve_right hτ.ne',zero_smul,sub_zero] at eq
  obtain ⟨u,du,ru,eu⟩ := ddbar_exact τ c ⟨_,eq⟩
  have m := hm.shift du ru
  rwa [eu,add_sub_cancel] at m

omit [PreconnectedSpace Y] in
private theorem test_bump (hd : PureDim Y 1) (τ : KForm Y) (x : Y) {U : Set Y} (hU : U ∈ 𝓝 x) :
    ∃ (f : Y → ℝ) (β : Form Y), Curvature β ∧ 0 < (manifoldIntegral β).re ∧
      (∀ y, f y ≤ 1) ∧ (∀ y, y ∉ U → f y = 0) ∧
      ∀ {n : ℕ} (e : Analytic.Chart Y (Cn n)) (z : Cn n), z ∈ e.target →
        β.eval e.symm z = (f (e.symm z) : ℂ) • τ.form.eval e.symm z := by
  obtain ⟨f,hf,ht,_,hb,he⟩ := HasBump.exists_bump hU
  have hs : SmoothOn (fun y => (f y : ℂ)) (⊤ : Opens Y) := fun y _ => (hf y).ofReal
  let b : Form Y := ofFun (fun y => (f y : ℂ)) hs
  have hr : bar b = b := by
    apply (hasDeg_ofFun hs).bar.ext (hasDeg_ofFun hs)
    intro y hy
    rw [value_bar,show b.value y = (f y : ℂ) from value_ofFun hy,Complex.conj_ofReal]
  have eq {n : ℕ} (e : Analytic.Chart Y (Cn n)) (z : Cn n) (hz : z ∈ e.target) :
      (b * τ.form).eval e.symm z = (f (e.symm z) : ℂ) • τ.form.eval e.symm z := by
    rw [Form.eval_mul,show b.eval e.symm z = algebraMap ℂ _ (f (e.symm z) : ℂ) from
      eval_ofFun (tests_chart e hz),Algebra.smul_def]
  have hp {n : ℕ} (e : Analytic.Chart Y (Cn n)) {m : ℕ} (B : Basis (Fin m) ℝ (Cn n))
      (hB : Paired B) (z : Cn n) (hz : z ∈ e.target) :
      0 < Analytic.Ext.eval B (τ.form.eval e.symm z) := by
    have q := (τ.positive e hz).eval_pow_pos B hB
    rwa [(cn_dim n).trans (pure_n hd e hz).symm,pow_one] at q
  refine ⟨f,b * τ.form,⟨?_,?_,?_⟩,?_,fun y => (hb y).2,
    fun y hy => notMem_tsupport_iff_eventuallyEq.mp (mt (@ht y) hy) |>.self_of_nhds,eq⟩
  · exact ((hasDeg_ofFun hs).mul τ.type.deg).d.eq_zero_of_dim fun y _ => ⟨1,hd y,by decide⟩
  · simpa using (hasType_ofFun hs).mul τ.type
  · rw [map_mul,hr,τ.real]
  · apply (Complex.pos_iff.mp (manifoldIntegral_pos _ ?_ x ?_)).1
    · intro n e m B hB z hz
      rw [eq e z hz,map_smul,smul_eq_mul]
      exact mul_nonneg (Complex.nonneg_iff.mpr ⟨(hb _).1,rfl⟩) (hp e B hB z hz).le
    · intro n e m B hB hx
      rw [eq e _ (e.map_source hx),e.left_inv hx,show f x = 1 from he.self_of_nhds,
        Complex.ofReal_one,one_smul]
      exact hp e B hB _ (e.map_source hx)

private theorem curve_test (hd : PureDim Y 1) (τ : KForm Y) (x : Y) {U : Set Y} (hU : U ∈ 𝓝 x)
    (D : HolLine Y) : ∃ K : ℝ, 0 < K ∧ ∀ M : HolLine Y,
      (¬ ∃ ξ, (frames M).HasMetric ξ ∧ Strict ξ) →
      ∃ (ζ : Form Y) (r : Y → ℝ), (frames (M * D)).HasMetric ζ ∧
        (∀ y, r y ≤ K) ∧ (∀ y, y ∉ U → r y < 0) ∧
        ∀ {n : ℕ} (e : Analytic.Chart Y (Cn n)) (z : Cn n), z ∈ e.target →
          ζ.eval e.symm z = (r (e.symm z) : ℂ) • τ.form.eval e.symm z := by
  obtain ⟨f,β,c,hβ,hf,ho,ev⟩ := test_bump hd τ x hU
  obtain ⟨δ,_,hm⟩ := (frames D).metric
  let I (α : Form Y) := (manifoldIntegral α).re
  have hτ : 0 < I τ.form := by
    obtain ⟨n,e,hx⟩ := CManifold.exists_dim x
    have s := strict_kform τ
    have p : Semipositive τ.form := fun _ g z hz v hv => (posCone_of (s g z hz) v hv).le
    have hpos := integral_pow_pos_of_strictAt hd τ (curvature_kform τ) p
      (x := x) ⟨n,e,hx,posCone_of (s e _ (e.map_source hx))⟩
    rw [pow_one] at hpos
    exact (Complex.pos_iff.mp hpos).1
  obtain ⟨K,hK⟩ := exists_gt (max (0 : ℝ) (I δ / I β))
  have hk := (le_max_left _ _).trans_lt hK
  refine ⟨K,hk,fun M h => ?_⟩
  obtain ⟨α,_,ha⟩ := (frames M).metric
  have hn : I α ≤ 0 := by
    by_contra! hpos
    exact h (strict_metric_of_integral_curve hd τ x ha (Complex.pos_iff.mpr ⟨hpos,
      (Complex.conj_eq_iff_im.mp (by rw [← manifoldIntegral_bar,ha.choose_spec.curvature.real])).symm⟩))
  let a := (K * I β - (I α + I δ)) / I τ.form
  have hq := (div_lt_iff₀ hβ).mp ((le_max_right _ _).trans_lt hK)
  have hpos : 0 < a := div_pos (by change I δ < K * I β at hq; linarith) hτ
  refine ⟨(K : ℂ) • β - (a : ℂ) • τ.form,fun y => K * f y - a,
    prescribe hd τ x (metric_mul ha hm) ((c.smul K).sub ((curvature_kform τ).smul a)) ?_,
    fun y => (sub_lt_self _ hpos).le.trans (mul_le_of_le_one_right hk.le (hf y)),
    fun y hy => by dsimp only; rw [ho y hy,mul_zero]; linarith,?_⟩
  · rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Complex.add_re,
      Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    change I α + I δ = K * I β - a * I τ.form
    rw [show a * I τ.form = _ from div_mul_cancel₀ _ hτ.ne']; ring
  · intro n e z hz
    rw [Form.eval_sub,Form.eval_smul,Form.eval_smul,ev e z hz,smul_smul,
      Complex.ofReal_sub,Complex.ofReal_mul,sub_smul]
end CurveTest

section BoundaryTest
variable {Y : SchFT ℂ} {D : Set Y.X} {w : Off D → ℝ} {B : Y.X.Line}
  {C : HolLine (Off D)} {g : Off D → ℂ} {ξ : Form Y.ratPt} {φ : Y.ratPt → ℝ}

private def edgeValue (D : Set Y.X) (p : Y.ratPt) : ℂ :=
  vals ((Y.π.anHolMap cxPt).rawMap (boundarySection D)) p

private theorem edge_ne (hs : OAI.NumberTheory.Vojta.Geometry.SNC Y.π D) (p : Off D) :
    edgeValue D p.val ≠ 0 := by
  rw [edgeValue,vals_hol,p.val.val.eval_ne_zero_iff,isUnit_boundarySection hs.isClosed hs.isCartier]
  exact p.property

private theorem edge_frame (hs : OAI.NumberTheory.Vojta.Geometry.SNC Y.π D) :
    ∃ t : (HolSheaf Y.ratPt).Rawˣ, ∀ p : Off D,
      (Y.holLine cxPt (boundaryLine D)).RegAt p.val t ∧ vals t.val p.val = edgeValue D p.val := by
  let s := (Y.π.anHolMap cxPt).rawMap (boundarySection D)
  have hc := (Y.π.anHolMap cxPt).reg_lineMap (cuts_boundary hs.isCartier).reg
  refine ⟨LineBundle.unitize s,fun p => ?_⟩
  have h : IsUnit (s p.val) := vals_isUnit.mp (edge_ne hs p)
  refine ⟨(hc p.val).unitize h,?_⟩
  exact congrArg (fun a => HolRing.value a) (LineBundle.unitize_apply h)

private theorem edge_equation (hs : OAI.NumberTheory.Vojta.Geometry.SNC Y.π D) (y : Y.ratPt) :
    ∃ (a : Equation D y) (t : (HolSheaf Y.ratPt).Rawˣ),
      (Y.holLine cxPt (boundaryLine D)).RegAt y t ∧
        ∀ z, a.radius z = ‖edgeValue D z‖ / ‖vals t.val z‖ := by
  obtain ⟨u,hu⟩ := (boundaryLine D).exists_frame y.val.support
  let u : Y.X.Rawˣ := u
  let a : Equation D y := ⟨(u⁻¹).val * boundarySection D,
    hu.frame_iff'.mp ((cuts_boundary hs.isCartier).reg _),by
      rw [(cuts_boundary hs.isCartier).stalk,Pi.mul_apply]
      exact (Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp (u⁻¹).isUnit y.val.support) (boundarySection D y.val.support)).symm⟩
  let m := (Y.π.anHolMap cxPt).rawMap
  let t := Units.map m.toMonoidHom u
  refine ⟨a,t,(Y.π.anHolMap cxPt).regAt_lineMap hu,fun z => ?_⟩
  rw [Equation.radius,← vals_hol Y cxPt]
  change ‖vals (m ((u⁻¹).val * boundarySection D)) z‖ = _
  rw [map_mul,show m (u⁻¹).val = (t⁻¹).val from rfl,map_mul,vals_inv,Pi.mul_apply,
    Pi.inv_apply,norm_mul,norm_inv,mul_comm,← div_eq_mul_inv]; rfl

private def ratioSq (D : Set Y.X) (g : Off D → ℂ) (w : Off D → ℝ) (φ : Y.ratPt → ℝ)
    (p : Off D) := (‖edgeValue D p.val‖ / (‖g p‖ * w p)) ^ 2 * Real.exp (-φ p.val)

private theorem ratio_zero [Smooth Y.π] (hs : OAI.NumberTheory.Vojta.Geometry.SNC Y.π D) (hw : ∀ p, 0 < w p)
    (hg : Presents D C B g (fun V v => Adapted D V (MetricCocycle.length w v)))
    (hm : (frames (Y.holLine cxPt B * Y.holLine cxPt (boundaryLine D))).Represents φ ξ)
    {y : Y.ratPt} (hy : y.val.support ∈ D) : Tendsto (ratioSq D g w φ) (punct D y) (𝓝 0) := by
  obtain ⟨V,u,v,ho,hx,hu,hv,ha⟩ := hg y
  obtain ⟨a,t,ht,he⟩ := edge_equation hs y
  obtain ⟨α,R,hα,_,hb⟩ := (ha y hx hy a).2
  have hr := (punct_val _ _).eventually (a.pos hs.isClosed)
  have h₀ := (MetricCocycle.radius_zero hs.isClosed hy a).rpow_const (p := 1 - α)
    (.inr (sub_pos.mpr hα).le)
  rw [Real.zero_rpow (sub_pos.mpr hα).ne'] at h₀
  have h₁ := h₀.const_mul R
  rw [mul_zero] at h₁
  have hl : Tendsto (fun p => a.radius p.val / MetricCocycle.length w v p) (punct D y) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
    · exact .of_forall fun p => div_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (hw p).le)
    · filter_upwards [hr,hb] with p hp h
      rw [div_eq_mul_inv,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one,mul_left_comm R]
      exact mul_le_mul_of_nonneg_left h hp.le
  obtain ⟨U,β,hy',_,eb,_⟩ := hm y _ ⟨u*t,(hu y hx).mul ht,rfl⟩
  have hv' := (Complex.continuous_re.continuousAt.comp
    (β.smoothOn_value hy').continuousAt).tendsto.neg.rexp.comp (punct_nhds D y)
  have lim := (hl.pow 2).mul hv'
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at lim
  apply lim.congr'
  filter_upwards [(punct_nhds D y).eventually (ho.eventually_mem hx),
    (punct_nhds D y).eventually (U.isOpen.eventually_mem hy')] with p hp hp'
  have hgu := norm_pos_iff.mpr (vals_ne u p.val)
  have hgt := norm_pos_iff.mpr (vals_ne t p.val)
  change (_ / _) ^ 2 * Real.exp (-(β.value p.val).re) = _
  rw [eb _ hp',Complex.ofReal_re,neg_sub,Real.exp_sub,Real.exp_log (by
    exact pow_pos (norm_pos_iff.mpr (vals_ne _ _)) _),Units.val_mul,map_mul,Pi.mul_apply,norm_mul,
    he,MetricCocycle.length,(hv p hp).2,norm_mul,ratioSq,Real.exp_neg]
  have := norm_pos_iff.mpr (hg.ne p)
  have := hw p
  field_simp

attribute [local instance] IsProjective.isProper in
private theorem max_off [IsProjective Y.π] [IsIntegral Y.X] (hs : OAI.NumberTheory.Vojta.Geometry.SNC Y.π D)
    {r : Off D → ℝ} (hc : Continuous r) (hp : ∀ p, 0 < r p)
    (hz : ∀ y : Y.ratPt, y.val.support ∈ D → Tendsto r (punct D y) (𝓝 0)) :
    ∃ p, ∀ q, r q ≤ r p := by
  classical
  let R := fun y : Y.ratPt => if h : y.val.support ∉ D then r ⟨y,h⟩ else 0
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
    · have ho : IsOpen {p : Y.ratPt | p.val.support ∉ D} :=
        hs.isClosed.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
      exact (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (g := R) (x := ⟨y,hy⟩)).mp
        (show ContinuousAt (R ∘ Subtype.val : Off D → ℝ) _ by rw [show (R ∘ Subtype.val : Off D → ℝ) = r from funext hr]; exact hc.continuousAt)
  obtain ⟨q⟩ := MetricCocycle.exists_off hs
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨q.val,trivial⟩ h.continuousOn
  have hpos := (hp q).trans_le ((hr q).symm.le.trans (hy (Set.mem_univ _)))
  by_cases hd : y.val.support ∉ D
  · exact ⟨⟨y,hd⟩,fun p => (hr p).symm.le.trans ((hy (Set.mem_univ _)).trans (hr ⟨y,hd⟩).le)⟩
  · exact False.elim (hpos.ne' (dite_eq_right hd))
end BoundaryTest

private theorem log_ratio (x y z r : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hr : 0 < r) (φ : ℝ) :
    φ - Real.log ((z / x * r) ^ 2) = -Real.log ((z * y) ^ 2) -
      Real.log ((r / (x * y)) ^ 2 * Real.exp (-φ)) := by
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,
    Real.log_pow,Real.log_pow,Real.log_mul (by positivity) hr.ne',Real.log_div hz.ne' hx.ne',
    Real.log_mul hz.ne' hy.ne',Real.log_div hr.ne' (by positivity),Real.log_mul hx.ne' hy.ne']
  ring

local notation "Tst" => W.T.holLine cxPt (boundaryLine W.edge)
local notation "wt" => baseWeight h W
local notation "imagePt" => (W.j.pt : P.O.ratPt → W.T.ratPt)

private theorem test_potential {g : Ω → ℂ} {φ : W.T.ratPt → ℝ}
    (hg : Presents W.edge ((baseCocycle h W).line ^ d) A g (fun V v => Adapted W.edge V
      (MetricCocycle.length (wt ^ d) v)))
    (hm : (frames (W.T.holLine cxPt A * Tst)).Represents φ η)
    {x : P.O.ratPt} {I : 𝓘} (hi : x ∈ I.domain h)
    (j : Analytic.Chart P.O.ratPt W.T.ratPt) (hj : x ∈ j.source) (ej : ⇑j = W.j.pt) :
    ∃ (U : TopologicalSpace.Opens W.T.ratPt) (u : Form W.T.ratPt U),
      j x ∈ U ∧ u.HasDeg 0 ∧ ddbar u = Form.restr le_top η ∧
      ∀ y ∈ U, u.value y = ↑((d : ℝ) * -Real.log (I.metric h (j.symm y)) -
        Real.log (ratioSq W.edge g (wt ^ d) φ (W.embed (j.symm y)))) := by
  obtain ⟨t,ht⟩ := edge_frame W.snc
  obtain ⟨V,u,v,ho,hx,hu,hv,-⟩ := hg (j x)
  let U : TopologicalSpace.Opens W.T.ratPt :=
    ⟨V ∩ (j.target ∩ j.symm ⁻¹' I.domain h),ho.inter
      (j.symm.continuousOn.isOpen_inter_preimage j.open_target (I.isOpen_domain h))⟩
  have em (y : W.T.ratPt) (hy : y ∈ U) : (W.embed (j.symm y)).val = y := by
    change W.j.pt (j.symm y) = y
    rw [← ej]; exact j.right_inv hy.2.1
  let r := (baseCocycle h W).frame I
  let q := fun y : W.T.ratPt => W.embed (j.symm y)
  let a := fun y => vals r.val (q y) ^ d / g (q y)
  have hv' (y : W.T.ratPt) (hy : y ∈ U) : (q y).val ∈ V := by
    change (W.embed _).val ∈ V
    rw [em y hy]; exact hy.1
  have hrat : HolOn (vals u.val / a) U := by
    intro y hy
    have hq : HolAt q y := regAt_subtype.mpr
      ((W.j.regAt_pt _).comp (j.symm_regAt hy.2.1))
    have hr : (q y) ∈ (baseCocycle h W).domain I := by
      change W.inside (W.embed (j.symm y)) ∈ I.domain h
      rw [W.inside_embed]; exact hy.2.2
    have huv := holAt_ratio (hv (q y) (hv' y hy)).1
      (show ((baseCocycle h W).line ^ d).RegAt (q y) (r ^ d : (HolSheaf Ω).Rawˣ) from
        ((baseCocycle h W).regular hr).pow d)
    apply (huv.comp hq).congr
    filter_upwards [U.isOpen.eventually_mem hy] with z hz
    change (vals v.val / vals (r ^ d : (HolSheaf Ω).Rawˣ).val) (q z) =
      vals u.val z / (vals r.val (q z) ^ d / g (q z))
    have eq : (q z).val = z := em z hz
    rw [Pi.div_apply,(hv (q z) (hv' z hz)).2,eq,Units.val_pow_eq_pow_val,map_pow,
      Pi.pow_apply,div_div_eq_mul_div,mul_comm]

  have hreg (y : W.T.ratPt) (hy : y ∈ U) : (Tst).RegAt y t := by
    have r := (ht (q y)).1
    rwa [show (q y).val = y from em y hy] at r
  obtain ⟨_,hξ,et⟩ := hm.local_on (U := U) (f := vals (u*t).val)
    (fun y hy => ⟨u*t,(hu y hy.1).mul (hreg y hy),rfl⟩)
  obtain ⟨w,hw',ew⟩ := hξ.change_frame (g := a * vals t.val) (fun _ _ => vals_ne _ _)
    (fun y _ => mul_ne_zero (div_ne_zero (pow_ne_zero _ (vals_ne r (q y))) (hg.ne _)) (vals_ne _ _))
    (by
      have e : vals (u*t).val / (a * vals t.val) = vals u.val / a := by
        rw [Units.val_mul,map_mul]; ext z
        simp only [Pi.div_apply,Pi.mul_apply,mul_div_mul_right _ _ (vals_ne t _)]
      rwa [e])
  refine ⟨U,w,⟨hx,j.map_source hj,?_⟩,hw'.deg,ew.trans et,fun y hy => ?_⟩
  · change j.symm (j x) ∈ I.domain h
    rwa [j.left_inv hj]
  · have he : I.metric h (j.symm y) = (‖vals r.val (q y)‖ * wt (q y)) ^ 2 := by
      have hi' := baseWeight_sq h W I (q y) (by
        change W.inside (W.embed (j.symm y)) ∈ I.domain h; rw [W.inside_embed]; exact hy.2.2)
      simpa only [baseMetric,q,W.inside_embed,MetricCocycle.length] using hi'
    have ev : vals t.val y = edgeValue W.edge y := by
      have e := (ht (q y)).2; rwa [show (q y).val = y from em y hy] at e
    rw [hw'.eq y hy,Pi.mul_apply,ev,lns,norm_mul]
    unfold a
    rw [norm_div,norm_pow]
    have eq := log_ratio _ _ _ _ (norm_pos_iff.mpr (hg.ne (q y)))
      (pow_pos (baseWeight_pos h W (q y)) d) (pow_pos (norm_pos_iff.mpr (vals_ne r (q y))) d)
      (norm_pos_iff.mpr (edge_ne W.snc (q y))) (φ y)
    rw [← mul_pow,pow_right_comm,← he,Real.log_pow (I.metric h (j.symm y)) d,← mul_neg,show (q y).val = y from em y hy] at eq
    apply congrArg Complex.ofReal
    change _ = _ - Real.log (ratioSq W.edge g (wt ^ d) φ (q y))
    rw [ratioSq,Pi.pow_apply,show (q y).val = y from em y hy]; exact eq

private theorem weight_smooth {x : P.O.ratPt} {I : 𝓘} (hi : x ∈ I.domain h) :
    SmoothAt (fun z => -Real.log (I.metric h z)) x :=
  (smooth_pluckerWeight (I.in_graph h hi)).comp (I.D.hol_flags h (I.in_sheet h hi)).smoothAt

private theorem test_max (ha : BasePower h W d A)
    (hm : (frames (W.T.holLine cxPt A * Tst)).HasMetric η) :
    ∃ x : P.O.ratPt, ∀ (I : 𝓘), x ∈ I.domain h →
      ∀ j : Analytic.Chart P.O.ratPt W.T.ratPt, x ∈ j.source → ⇑j = W.j.pt →
      ∃ (U : TopologicalSpace.Opens W.T.ratPt) (u : Form W.T.ratPt U),
        j x ∈ U ∧ u.HasDeg 0 ∧ ddbar u = Form.restr le_top η ∧
        (∀ y ∈ U, u.value y = ↑(u.value y).re) ∧
        IsLocalMax (fun z => (d : ℝ) * -Real.log (I.metric h z) - (u.value (j z)).re) x := by
  obtain ⟨g,hg⟩ := ha
  obtain ⟨φ,hm⟩ := hm
  let r := ratioSq W.edge g (wt ^ d) φ
  have hr (p : Ω) : 0 < r p := by
    have hw := baseWeight_pos h W p
    have hs := norm_pos_iff.mpr (edge_ne W.snc p)
    have hn := norm_pos_iff.mpr (hg.ne p)
    dsimp only [r,ratioSq,Pi.pow_apply]; positivity
  have loc {x : P.O.ratPt} {I : 𝓘} (hi : x ∈ I.domain h)
      (j : Analytic.Chart P.O.ratPt W.T.ratPt) (hj : x ∈ j.source) (ej : ⇑j = W.j.pt) :
      ∃ (U : TopologicalSpace.Opens W.T.ratPt) (u : Form W.T.ratPt U),
        j x ∈ U ∧ u.HasDeg 0 ∧ ddbar u = Form.restr le_top η ∧
        (∀ y ∈ U, u.value y = ↑(u.value y).re) ∧
        (fun z => (d : ℝ) * -Real.log (I.metric h z) - (u.value (j z)).re) =ᶠ[𝓝 x]
          fun z => Real.log (r (W.embed z)) := by
    obtain ⟨U,u,hx,hu,he,eq⟩ := test_potential h W hg hm hi j hj ej
    refine ⟨_,_,hx,hu,he,fun y hy => by rw [eq y hy,Complex.ofReal_re],?_⟩
    filter_upwards [j.open_source.eventually_mem hj,
      (j.regAt hj).continuousAt.eventually (U.isOpen.eventually_mem hx)] with z hz hz'
    rw [eq _ hz',j.left_inv hz,Complex.ofReal_re,sub_sub_cancel]
  have hc : Continuous (r ∘ W.embed) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
    obtain ⟨j,hj,ej,-⟩ := (W.j.holIsoAt_pt x).exists_chart_subset Filter.univ_mem
    obtain ⟨U,u,hx,_,_,_,he⟩ := loc hi j hj ej
    have ht := ((weight_smooth h hi).continuousAt.const_mul (d : ℝ)).sub
      (Complex.continuous_re.continuousAt.comp ((u.smoothOn_value hx).continuousAt.comp
        (j.regAt hj).continuousAt))
    apply ht.rexp.congr
    filter_upwards [he] with z hz
    exact (congrArg Real.exp hz).trans (Real.exp_log (hr _))
  have hc' : Continuous r := by
    simpa only [Function.comp_def,W.embed_inside] using hc.comp W.continuous_inside
  obtain ⟨p,hp⟩ := max_off W.snc hc' hr (fun _ hy => ratio_zero W.snc
    (fun q => pow_pos (baseWeight_pos h W q) d) hg hm hy)
  refine ⟨W.inside p,fun I hi j hj ej => ?_⟩
  obtain ⟨_,_,hx,hu,he,hv,eq⟩ := loc hi j hj ej
  refine ⟨_,_,hx,hu,he,hv,?_⟩
  filter_upwards [eq] with z hz
  have eqx := eq.self_of_nhds
  dsimp only at eqx
  rw [hz,eqx,W.embed_inside]
  exact Real.log_le_log (hr _) (hp _)

/-- Diagonal of the actual Griffiths curvature in open-window coordinates. -/
def graphDiagonal {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n)) (x : P.O.ratPt) (v : Cn n) : ℝ :=
  let t := dHol c.symm (c x) ((tgModel (c x)).symm v)
  (levi F P.wholeRefinement h (c.symm (c x)) t t).re / Real.pi

private theorem graph_trace {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n))
    {x : P.O.ratPt} (hc : x ∈ c.source) {I : 𝓘} (hi : x ∈ I.domain h) (v : Cn n) :
    graphDiagonal h c x v = traceDir (fun z => -Real.log (I.metric h (c.symm z))) (c x) v := by
  have hi' : c.symm (c x) ∈ I.domain h := by rwa [c.left_inv hc]
  have hs : ContDiffAt ℝ ∞ (fun z => -Real.log (I.metric h (c.symm z))) (c x) :=
    ((weight_smooth h hi').comp (c.symm_regAt (c.map_source hc)).smoothAt).contDiffAt
  rw [traceDir,hessian_of_levi_limit (hs.of_le (by simp)) v
    (I.metric_levi_limit h c (c.map_source hc) hi' v)]
  rfl

/-- A genuine contact inequality in every dimension. A single point works for
all chart directions. The smooth metric is any test metric on `A ⊗ O(edge)`;
it is not assumed to agree with the singular Griffiths length anywhere. -/
theorem BasePower.contact_curvature (ha : BasePower h W d A)
    (hm : (frames (W.T.holLine cxPt A * Tst)).HasMetric η) :
    ∃ x : P.O.ratPt, ∀ (j : Analytic.Chart P.O.ratPt W.T.ratPt), x ∈ j.source → ⇑j = W.j.pt →
      ∀ {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n)), x ∈ c.source → ∀ v : Cn n,
      (d : ℝ) * graphDiagonal h c x v ≤
        (flat (η.eval (j.symm.trans c).symm (c x)) v v).re := by
  obtain ⟨x,hx⟩ := test_max h W ha hm
  refine ⟨x,fun j hj ej n c hc v => ?_⟩
  obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
  obtain ⟨U,u,hy,hu,he,hr,hmax⟩ := hx I hi j hj ej
  let e := j.symm.trans c
  have hz : c x ∈ e.target := ⟨c.map_source hc,show c.symm (c x) ∈ j.source by rwa [c.left_inv hc]⟩
  have hp : e.symm (c x) ∈ U := by
    change j (c.symm (c x)) ∈ U; rwa [c.left_inv hc]
  let g := fun z => (u.value (e.symm z)).re
  have hv : u.value ∘ e.symm =ᶠ[𝓝 (c x)] fun z => (g z : ℂ) := by
    filter_upwards [(e.symm_regAt hz).continuousAt.eventually (U.isOpen.eventually_mem hp)] with z h'
    exact hr _ h'
  have hg : ContDiffAt ℝ 2 g (c x) := by
    have hs : ContDiffAt ℝ ∞ (u.value ∘ e.symm) (c x) :=
      ((u.smoothOn_value hp).comp (e.symm_regAt hz).smoothAt).contDiffAt
    exact (Complex.reCLM.contDiff.contDiffAt.comp _ hs).of_le (by simp)
  have hi' : c.symm (c x) ∈ I.domain h := by rwa [c.left_inv hc]
  have hs : ContDiffAt ℝ ∞ (fun z => -Real.log (I.metric h (c.symm z))) (c x) :=
    ((weight_smooth h hi').comp (c.symm_regAt (c.map_source hc)).smoothAt).contDiffAt
  rw [graph_trace h c hc hi,diagonal_chern hz hp hu he,chernEval_congr hv,
    real_diagonal hg,Complex.ofReal_re]
  apply trace_le_at_max (hs.of_le (by simp)) hg _ v
  have hm' : IsLocalMax (fun z => (d : ℝ) * -Real.log (I.metric h z) - (u.value (j z)).re)
      (c.symm (c x)) := by rwa [c.left_inv hc]
  exact hm'.comp_continuous (c.symm_regAt (c.map_source hc)).continuousAt

private theorem graph_nonneg {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n))
    (x : P.O.ratPt) (v : Cn n) : 0 ≤ graphDiagonal h c x v :=
  div_nonneg (((levi_semipositive F P.wholeRefinement h _).2 _).1) Real.pi_pos.le

private theorem graph_pos {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n))
    {x : P.O.ratPt} (hc : x ∈ c.source) (hr : ImmersedMetric.Regular (levi F P.wholeRefinement h x))
    {v : Cn n} (hv : v ≠ 0) : 0 < graphDiagonal h c x v := by
  have hr' : ImmersedMetric.Regular (levi F P.wholeRefinement h (c.symm (c x))) := by
    rwa [c.left_inv hc]
  apply div_pos (hr'.pos _ _) Real.pi_pos
  have hinj := (c.symm.holIsoAt (c.map_source hc)).bijective_dHol.1.comp
    (tgModel (c x)).symm.injective
  exact fun e => hv (hinj (by simpa only [Function.comp_apply,map_zero] using e))

private theorem continuous_graph {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n))
    {x : P.O.ratPt} (hc : x ∈ c.source) (v : Cn n) :
    ContinuousAt (fun y => graphDiagonal h c y v) x := by
  obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
  have hi' : c.symm (c x) ∈ I.domain h := by rwa [c.left_inv hc]
  have hs : ContDiffAt ℝ ∞ (fun z => -Real.log (I.metric h (c.symm z))) (c x) :=
    ((weight_smooth h hi').comp (c.symm_regAt (c.map_source hc)).smoothAt).contDiffAt
  apply ((continuous_traceDir hs v).comp (c.regAt hc).continuousAt).congr
  filter_upwards [c.open_source.eventually_mem hc,(I.isOpen_domain h).eventually_mem hi] with y hy hy'
  exact (graph_trace h c hy hy' v).symm

private def background (τ : KForm W.T.ratPt) (j : Analytic.Chart P.O.ratPt W.T.ratPt)
    {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n)) (x : P.O.ratPt) (v : Cn n) : ℝ :=
  (flat (τ.form.eval (j.symm.trans c).symm (c x)) v v).re

private theorem continuous_background (τ : KForm W.T.ratPt) (j : Analytic.Chart P.O.ratPt W.T.ratPt)
    {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n)) {x : P.O.ratPt} (hj : x ∈ j.source)
    (hc : x ∈ c.source) (v : Cn n) : ContinuousAt (fun y => background W τ j c y v) x := by
  let e := j.symm.trans c
  have hz : c x ∈ e.target := ⟨c.map_source hc,show c.symm (c x) ∈ j.source by rwa [c.left_inv hc]⟩
  have ht : Tests ⊤ e.symm (c x) := ⟨(e.symm_regAt hz).smoothAt,trivial⟩
  have hs : ContinuousAt (fun z => (flat (τ.form.eval e.symm z) v v).re) (c x) := by
    simp only [flat_apply]
    exact Complex.continuous_re.continuousAt.comp
      ((Analytic.Ext.eval ![v,Kahler.J v]).continuous_of_finiteDimensional.continuousAt.comp
        (τ.form.smoothAt_eval ht).continuousAt)
  exact hs.comp (c.regAt hc).continuousAt

/-- A fixed chart and just one nonzero direction suffice. Both the open
neighbourhood and the positive lower bound are independent of tensor degree. -/
private theorem patch_bound (τ : KForm W.T.ratPt) (dim : PureDim W.T.ratPt 1) :
    ∃ (p : W.T.ratPt) (U : Set W.T.ratPt) (ε : ℝ), U ∈ 𝓝 p ∧ 0 < ε ∧
      ∀ x : P.O.ratPt, imagePt x ∈ U →
        ∃ (j : Analytic.Chart P.O.ratPt W.T.ratPt) (c : Analytic.Chart P.O.ratPt (Cn 1))
          (v : Cn 1), x ∈ j.source ∧ ⇑j = W.j.pt ∧ x ∈ c.source ∧ v ≠ 0 ∧
          background W τ j c x v * ε < graphDiagonal h c x v := by
  obtain ⟨q⟩ := MetricCocycle.exists_off W.snc
  have : Nonempty P.wholeRefinement.patch.O.ratPt := ⟨W.inside q⟩
  obtain ⟨x,hr⟩ := (levi_regular_open_dense F P.wholeRefinement h).2.nonempty
  obtain ⟨j,hj,ej,-⟩ := (W.j.holIsoAt_pt x).exists_chart_subset Filter.univ_mem
  obtain ⟨c,hc⟩ := (W.j.holIsoAt_pt x).hasDim_iff.mpr (dim _)
  let v : Cn 1 := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨ε,hε,hlt⟩ := exists_pos_mul_lt (graph_pos h c hc hr hv) (background W τ j c x v)
  let V := {y | y ∈ j.source ∧ y ∈ c.source ∧ background W τ j c y v * ε < graphDiagonal h c y v}
  have hv' : V ∈ 𝓝 x := by
    have ht := ((continuous_graph h c hc v).sub
      ((continuous_background W τ j c hj hc v).mul_const ε)).tendsto
    filter_upwards [j.open_source.eventually_mem hj,c.open_source.eventually_mem hc,
      ht.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with y hy hy' hlt'
    exact ⟨hy,hy',sub_pos.mp hlt'⟩
  have hi := W.j.isOpenEmbedding_pt cxPt
  refine ⟨imagePt x,imagePt '' V,ε,hi.image_mem_nhds.mpr hv',hε,?_⟩
  rintro y ⟨z,hz,he⟩
  obtain rfl := hi.injective he
  exact ⟨j,c,v,hz.1,ej,hz.2.1,hv,hz.2.2⟩

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

private theorem contact_factor (ha : BasePower h W d A)
    (hm : (frames (W.T.holLine cxPt A * Tst)).HasMetric η)
    (τ : KForm W.T.ratPt) (r : W.T.ratPt → ℝ)
    (he : ∀ {n : ℕ} (e : Analytic.Chart W.T.ratPt (Cn n)) (z : Cn n), z ∈ e.target →
      η.eval e.symm z = (r (e.symm z) : ℂ) • τ.form.eval e.symm z) :
    ∃ x : P.O.ratPt, ∀ (j : Analytic.Chart P.O.ratPt W.T.ratPt), x ∈ j.source → ⇑j = W.j.pt →
      ∀ (c : Analytic.Chart P.O.ratPt (Cn 1)), x ∈ c.source → ∀ v : Cn 1, v ≠ 0 →
        0 < background W τ j c x v ∧ (d : ℝ) * graphDiagonal h c x v ≤
          r (imagePt x) * background W τ j c x v := by
  obtain ⟨x,hx⟩ := ha.contact_curvature h W hm
  refine ⟨x,fun j hj ej c hc v hv => ?_⟩
  let e := j.symm.trans c
  have hz : c x ∈ e.target := ⟨c.map_source hc,show c.symm (c x) ∈ j.source by rwa [c.left_inv hc]⟩
  have hy : e.symm (c x) = imagePt x := by
    change j (c.symm (c x)) = _; rw [c.left_inv hc,ej]
  refine ⟨posCone_of (τ.positive e hz) v hv,(hx j hj ej c hc v).trans_eq ?_⟩
  unfold background
  rw [he e _ hz,hy,flat_apply,flat_apply,map_smul,smul_eq_mul,Complex.re_ofReal_mul]

attribute [local instance] IsProjective.isProper in
/-- For a curve, every sufficiently high *actual* adapted prolongation is
ample. No assumed smooth metric, no identification of different degrees,
and no estimate giving existence of the prolongations are needed. -/
theorem eventual_ample_curve {x : W.T.ratPt} (hx : cdim x = 1) :
    ∀ᶠ m : ℕ in atTop, ∀ B : W.T.X.Line, BasePower h W m B → B.IsAmple := by
  let : PreconnectedSpace W.T.ratPt := (W.T.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := W.T.ratPt))).mpr cdim_eventually
  have dim : PureDim W.T.ratPt 1 := fun y => hasDim_iff.mpr
    ((loc.apply_eq_of_preconnectedSpace y x).trans hx)
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := W.T.π)
  obtain ⟨fsForm,_⟩ := FS.reference (ι := ι)
  let τ := kform W.T cxPt i fsForm
  obtain ⟨p,U,ε,hU,hε,hb⟩ := patch_bound h W τ dim
  obtain ⟨K,_,ht⟩ := curve_test dim τ p hU Tst
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (K / ε))] with m hm
  intro B hB
  suffices hs : ∃ ξ, (frames (W.T.holLine cxPt B)).HasMetric ξ ∧ Strict ξ by
    obtain ⟨_,hM,hS⟩ := hs
    exact ample_of_iso_strict W.T cxPt (.refl _) hM hS
  by_contra hn
  obtain ⟨ζ,r,hM,hr,ho,he⟩ := ht _ hn
  obtain ⟨y,hy⟩ := contact_factor h W hB hM τ r he
  have hu : imagePt y ∈ U := by
    by_contra hu'
    obtain ⟨j,hj,ej,-⟩ := (W.j.holIsoAt_pt y).exists_chart_subset Filter.univ_mem
    obtain ⟨c,hc⟩ := (W.j.holIsoAt_pt y).hasDim_iff.mpr (dim _)
    let v : Cn 1 := fun _ => 1
    have hv : v ≠ 0 := fun hh => one_ne_zero (congrFun hh 0)
    obtain ⟨hp,hq⟩ := hy j hj ej c hc v hv
    exact (mul_neg_of_neg_of_pos (ho _ hu') hp).not_ge
      ((mul_nonneg (Nat.cast_nonneg _) (graph_nonneg h c y v)).trans hq)
  obtain ⟨j,c,v,hj,ej,hc,hv,hl⟩ := hb y hu
  obtain ⟨hp,hq⟩ := hy j hj ej c hc v hv
  have hk := (hr (imagePt y)).trans_lt ((div_lt_iff₀ hε).mp hm)
  apply hq.not_gt
  calc
    _ < (m : ℝ) * ε * background W τ j c y v := mul_lt_mul_of_pos_right hk hp
    _ = (m : ℝ) * (background W τ j c y v * ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _)

/-- Existence in unbounded degrees is enough. -/
theorem baseBig_of_often_curve {x : W.T.ratPt} (hx : cdim x = 1)
    (ho : ∃ᶠ m : ℕ in atTop, ∃ B : W.T.X.Line, BasePower h W m B) : BaseBig h W := by
  obtain ⟨m,⟨B,hB⟩,hm,ha⟩ := (ho.and_eventually
    ((eventually_gt_atTop 0).and (eventual_ample_curve h W hx))).exists
  exact ⟨m,B,hm,hB,(ha B hB).big⟩

/-- With the base log-gauge estimate, the curve case needs no further
positivity hypothesis, even for a singular Griffiths length. -/
theorem baseBig_of_curve (hg : BaseEstimate h W) {x : W.T.ratPt} (hx : cdim x = 1) :
    BaseBig h W := by
  obtain ⟨N,hN,-⟩ := baseFamily h W hg
  exact baseBig_of_often_curve h W hx (Eventually.frequently (Eventually.of_forall
    fun m => ⟨N m,hN m⟩))

#print axioms WindowCompletion.big_boundary
#print axioms MetricCocycle.extend_vanishing
#print axioms baseBig_of_positiveOrder
#print axioms baseBig_of_weak
#print axioms baseBig_of_modified_weak
#print axioms SmoothMarked.basePower
#print axioms SmoothMarked.strictAt
#print axioms SmoothMarked.semipositive
#print axioms SmoothMarked.approximable
#print axioms baseBig_of_smooth_curve
#print axioms baseBig_of_smooth_thin
#print axioms baseBig_of_smooth_correction
#print axioms BasePower.contact_curvature
#print axioms eventual_ample_curve
#print axioms baseBig_of_often_curve
#print axioms baseBig_of_curve
end SelectedFrame.GriffithsPatch
end Positive.Active
end
