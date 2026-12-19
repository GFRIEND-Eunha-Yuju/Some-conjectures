import DengVolumePositive

/-! # A volume comparison for varying marked powers

The analytic mass is on a fixed twist of the marked extension, not on the
extension itself. We estimate the loss on removing the twist by a second
Hilbert function upstairs. In particular no effective comparison section
has to remain nonzero upon restriction to a particular cut.

The normalized Hilbert coefficient is computed by a finite set of smooth
successive cuts. The remaining analytic comparison with that point count
is a **condition**, not an identification of Chern and algebraic degrees.
The last test allows both multiplicative and additive losses. Generation
is only tested on the boundary, with no assumption of a single line whose
powers give all the markings.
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

namespace Deng.SmoothMetric.Morse
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry.Numerical
open private grow stretch timesSteps from DengBaseVolume
open private vanishing_high from OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
open private Cut.ses from OAI.NumberTheory.Vojta.Geometry.Numerical.RestrictionInequalities

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} {π : X ⟶ Sp k}
  [IsProjective π] [Smooth π] {A H R : X.Line} {m d : ℕ}

/-- The Bertini cut used for vanishing may be empty and the ambient scheme
may have several components. Keep the dimension relation pointwise. -/
private theorem smooth_slice (hp : Numerical.Pure π m) (hh : H.IsVeryAmple π) :
    ∃ (Z : Scheme.{0}) (j : Z ⟶ X) (_ : IsClosedImmersion j) (_ : Smooth (j ≫ π))
      (s : X.Raw), Cut j H s ∧ ∀ z : Z, (j ≫ π).rdim z + 1 = m := by
  have := IsProjective.isProper π
  have h : π.SNC (fun (_ : Empty) => ⊤) := Scheme.Hom.snc_empty.mpr inferInstance
  obtain ⟨ι,_,t,ht,_⟩ := LineBundle.isVeryAmple_iff.mp hh
  let := Fintype.ofFinite ι
  obtain ⟨c,I,hI,hb⟩ := (h.bertini H.reg_zero ht.reg (ht.hasCoords.jetSeparatesAt π)).exists
  let s : X.Raw := ∑ i, π.spCoord (c i) * t i
  have hs : Cuts I H s := ⟨π.reg_sum_spCoord ht.reg c, by simpa only [zero_add] using hI⟩
  refine ⟨_,I.subschemeι,inferInstance,(hb.stratum_one none I.ker_subschemeι).smooth,s,
    ⟨by rwa [I.ker_subschemeι],fun x ↦ isRegular_iff_mem_nonZeroDivisors.mpr
      (hs.regular (hb.isCartier none) x)⟩,fun z ↦ ?_⟩
  have e := (hb.sncAt (I.subschemeι z)).rdim_stratum_range
    (e := fun _ : Unit => none) (fun _ _ _ => rfl) (by rw [iSup_const]; exact I.ker_subschemeι)
  rw [hp _, Nat.card_unique] at e
  exact e.symm

/-! ## A finite geometric calibration of the Hilbert coefficient -/
section Flag

/-- The actual cardinality left after successive smooth very ample cuts.
Each section lives on the preceding slice; it need not lift to the ambient
variety. Disconnected and empty intermediates are allowed. -/
inductive SliceCount {k : Type} [Field k] :
    ∀ {X : Scheme.{0}}, (X ⟶ Sp k) → X.Line → ℕ → ℕ → Prop where
  | zero {X : Scheme.{0}} {π : X ⟶ Sp k} {A : X.Line} [Finite X] [DiscreteTopology X] :
      SliceCount π A 0 (Nat.card X)
  | step {X Y : Scheme.{0}} {π : X ⟶ Sp k} {A : X.Line} {m t : ℕ} {s : X.Raw}
      {j : Y ⟶ X} [IsClosedImmersion j] [Smooth (j ≫ π)] (hc : Cut j A s)
      (hp : Numerical.Pure (j ≫ π) m) (h : SliceCount (j ≫ π) (j.lineMap A) m t) :
      SliceCount π A (m+1) t

theorem exists_sliceCount (hp : Numerical.Pure π m) (ha : A.IsVeryAmple π) :
    ∃ t, SliceCount π A m t := by
  induction m generalizing X with
  | zero =>
    rcases isEmpty_or_nonempty X with h|h
    · exact ⟨_,.zero⟩
    obtain ⟨_,_⟩ := discrete_of_dim π (by rw [hp.dim]; simp)
    exact ⟨_,.zero⟩
  | succ m ih =>
    obtain ⟨Y,j,_,_,_,hc,hy⟩ := smooth_slice hp ha
    have := IsProjective.of_isClosedImmersion j
    have hY : Numerical.Pure (j ≫ π) m := fun y ↦ Nat.succ.inj (hy y)
    obtain ⟨t,ht⟩ := ih hY (ha.pull_immersion j)
    exact ⟨t,.step hc hY ht⟩

omit [IsAlgClosed k] in
private theorem simple_stalk [DiscreteTopology X] (π : X ⟶ Sp k) [IsProjective π]
    [Smooth π] (x : X) : Module.length (X.Os x) (X.Os x) = 1 := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := Smooth.isReduced π
  have h : Module.length (X.Os x) (X.Os x) < ⊤ :=
    Scheme.length_os_lt_top.mpr fun _ hy ↦ (Specializes.eq hy).le
  have : IsArtinianRing (X.Os x) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h.ne)).2
  let := (IsArtinianRing.isField_of_isReduced_of_isLocalRing (X.Os x)).toField
  exact Module.length_eq_one _ _

/-- The normalized difference convention in `Leading` counts geometric
points, without factorials, lengths, or an analytic comparison axiom. -/
theorem SliceCount.leading {t : ℕ} (hc : SliceCount π A m t) (ha : A.IsVeryAmple π) :
    Leading m (fun n => hd π (A ^ n)) t := by
  induction m generalizing X with
  | zero =>
    cases hc
    let := Fintype.ofFinite X
    apply Eventually.of_forall
    intro n
    change hd π (A ^ n) = (Nat.card X : ℤ)
    rw [hd_discrete,finsum_eq_sum_of_fintype]
    simp [simple_stalk π,Nat.card_eq_fintype_card]
  | succ m ih =>
    cases hc with
    | @step _ Y _ _ _ _ s j _ _ hj _ ht =>
      have := IsProjective.of_isClosedImmersion j
      refine Leading.succ.mpr ((ih ht (ha.pull_immersion j)).congr ?_)
      filter_upwards [hj.eventually ha 1] with n hn
      rw [mul_one,map_zpow] at hn
      rw [zpow_sub,zpow_one,← div_eq_mul_inv,hn]

#print axioms exists_sliceCount
#print axioms SliceCount.leading
end Flag

/-- Uniform Serre vanishing along the whole nonnegative second ray. -/
theorem vanishing_ray (hp : Numerical.Pure π m) (ha : A.IsVeryAmple π)
    (hh : H.IsVeryAmple π) :
    ∀ᶠ n : ℤ in atTop, ∀ r : ℕ, (A ^ n * H ^ r).toMod.Acyclic := by
  induction m using Nat.strong_induction_on generalizing X with
  | h m ih =>
    obtain ⟨Z,j,_,_,s,hj,hz⟩ := smooth_slice hp hh
    have := IsProjective.of_isClosedImmersion j
    have hZ : ∀ᶠ n : ℤ in atTop, ∀ r : ℕ,
        (j.lineMap A ^ n * j.lineMap H ^ r).toMod.Acyclic := by
      rcases isEmpty_or_nonempty Z with h|h
      · exact Eventually.of_forall fun _ _ ↦ (LineBundle.fp _).qc.acyclic
      · have hm := hz (Classical.choice h)
        exact ih (m-1) (by omega) (π := j ≫ π) (fun y ↦ by have := hz y; omega)
          (ha.pull_immersion j) (hh.pull_immersion j)
    filter_upwards [vanishing_high ha 1,hZ] with n hn hn'
    intro r
    induction r with
    | zero => rwa [pow_zero]
    | succ r ir =>
      let L := A ^ n * H ^ (r+1)
      obtain ⟨_,he⟩ := Cut.ses hj L
      apply he.acyclic_mid
      · simpa only [L,pow_succ,← mul_assoc,mul_div_cancel_right] using ir
      · have hz' : (j.lineMap L).toMod.Acyclic := by
          rw [show L = _ * _ from rfl,map_mul,map_pow,map_zpow]; exact hn' _
        intro i hi
        have := hz' i hi
        exact ((j.map𝒪.isPush_counitMod (j.lineMap L).toMod).bijective_H_closed
          (IsClosedImmersion.isClosedEmbedding j) i).injective.subsingleton

variable {j : Y ⟶ X} [Nonempty Y] [IsClosedImmersion j] [IsProjective (j ≫ π)]
  [Smooth (j ≫ π)] {s : X.Raw}

/-- A stack of `r` restriction quotients, each at least as large as the
untwisted restriction. Vanishing is uniform in the height of the stack. -/
private theorem stack (hp : Numerical.Pure π m) (ha : A.IsVeryAmple π)
    (hh : H.IsVeryAmple π) (hj : Cut j H s) :
    ∀ᶠ n : ℤ in atTop, ∀ r : ℕ, (r:ℤ) * hd (j ≫ π) (j.lineMap A ^ n) ≤
      hd π (A ^ n * H ^ r) := by
  filter_upwards [vanishing_ray hp ha hh] with n hn
  intro r
  induction r with
  | zero => rw [Nat.cast_zero,zero_mul]; exact hd_nonneg ..
  | succ r ih =>
    have e := (hj.restriction π (A ^ n * H ^ (r+1))).2.2 (by
      rw [pow_succ,← mul_assoc,mul_div_cancel_right]; exact hn r)
    have h := grow (j ≫ π) (j.lineMap A ^ n) _ ((hh.globallyGenerated.pow (r+1)).pull j)
    rw [map_mul,map_zpow,pow_succ,← mul_assoc,mul_div_cancel_right] at e
    rw [pow_succ] at h
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,← mul_assoc]
    omega

variable [IsIntegral X]

/-- An effective upper bound upstairs suffices. We do not pull back an effective
section to the cut: it might vanish identically on a whole component. -/
theorem slice_bound (hp : Numerical.Pure π (m+1)) (ha : A.IsVeryAmple π)
    (hh : H.IsVeryAmple π) (hj : Cut j H s) (hd' : 0 < d)
    (he : Eff (R ^ d / (A * H ^ d))) {ρ ν : ℤ}
    (hr : Leading (m+1) (fun n => hd π (R ^ n)) ρ)
    (hv : Leading m (fun n => hd (j ≫ π) (j.lineMap A ^ n)) ν) :
    ((m:ℤ)+1) * ν ≤ (d:ℤ)^m * ρ := by
  have hdz : 0 < (d:ℤ) := by exact_mod_cast hd'
  have hh' := ((stretch hr hdz).shift 1).sub ((timesSteps hv).mul d)
  suffices h : 0 ≤ (d:ℤ)^(m+1) * ρ - d * (((m:ℤ)+1) * ν) by
    rw [pow_succ',mul_assoc] at h
    exact le_of_mul_le_mul_left (sub_nonneg.mp h) hdz
  apply hh'.nonneg
  filter_upwards [stack hp ha hh hj,eventually_ge_atTop (0:ℤ)] with n hn hn'
  rw [← Int.toNat_of_nonneg hn'] at hn ⊢
  generalize n.toNat = t at hn ⊢
  apply sub_nonneg.mpr
  rw [← mul_assoc,← Nat.cast_succ,← Nat.cast_mul,zpow_natCast,zpow_natCast]
  refine (hn (d*(t+1))).trans ?_
  have h := hd_le_mul π ((he.pow (t+1)).mul ha.globallyGenerated.eff)
    (A ^ (t:ℤ) * H ^ (d*(t+1)))
  refine h.trans_eq ?_
  rw [zpow_natCast,div_pow,mul_pow,← pow_mul,← pow_mul,pow_succ A,
    mul_comm (_ / _) A,← mul_assoc,mul_right_comm (A ^ t),
    mul_div_cancel]

/-- The degree test for an arbitrary very ample perturbation `A`, not
necessarily of the form `H * L^d`. The cost is of order `d^m`. -/
theorem big_of_effective_ceiling (hp : Numerical.Pure π (m+1)) (ha : A.IsVeryAmple π)
    (hh : H.IsVeryAmple π) (hd' : 0 < d) (he : Eff (R ^ d / (A * H ^ d))) {ρ μ : ℤ}
    (hr : Leading (m+1) (fun n => hd π (R ^ n)) ρ)
    (hu : Leading (m+1) (fun n => hd π (A ^ n)) μ) (hg : (d:ℤ)^m * ρ < μ) : Big (A / H) := by
  have := IsProjective.isProper π
  obtain ⟨_,_,i,_,_,_,hy,_,hi⟩ := hyperplane hh hp
  obtain ⟨ν,hν⟩ := leading hy (ha.pull_immersion i)
  exact big_of_morse hi hh hu hν ((slice_bound hp ha hh hi hd' he hr hν).trans_lt hg)

end Deng.SmoothMetric.Morse

open Scheme.IdealSheafData
namespace Deng.MetricCocycle
open private edge_equation edge_ne edge_frame edgeValue radius_zero from DengBasePositive
variable {Y : SchFT ℂ} {D : Set Y.X} {L : HolLine (Off D)} {w : Off D → ℝ}
  {A B : Y.X.Line} {g : Off D → ℂ}

/-- One copy of the reduced divisor more than absorbs the reciprocal pole
of an adapted frame. The reference frame `t` need not define the equation
at the new centre `y`. -/
private theorem reciprocal_zero (hs : SNC Y.π D) (hw : ∀ p, 0 < w p)
    {v : (HolSheaf (Off D)).Rawˣ} {t : (HolSheaf Y.ratPt).Rawˣ}
    {U : Set Y.ratPt} (had : Adapted D U (length w v)) {y : Y.ratPt} (hy : y ∈ U)
    (hd : y.val.support ∈ D) (ht : (Y.holLine cxPt (boundaryLine D)).RegAt y t) :
    Tendsto (fun p : Off D ↦ ‖edgeValue D p.val‖ / ‖vals t.val p.val‖ / length w v p)
      (punct D y) (𝓝 0) := by
  obtain ⟨a,u,hu,he⟩ := edge_equation hs y
  obtain ⟨α,R,hα,_,hb⟩ := (had y hy hd a).2
  have hp := (punct_val _ _).eventually (a.pos hs.isClosed)
  have h₀ := (radius_zero hs.isClosed hd a).rpow_const (p := 1 - α)
    (.inr (sub_pos.mpr hα).le)
  rw [Real.zero_rpow (sub_pos.mpr hα).ne'] at h₀
  have h₁ := h₀.const_mul R
  rw [mul_zero] at h₁
  have hl : Tendsto (fun p ↦ a.radius p.val / length w v p) (punct D y) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
    · exact .of_forall fun p ↦ div_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (hw p).le)
    · filter_upwards [hp,hb] with p hr h
      rw [div_eq_mul_inv,sub_eq_add_neg,Real.rpow_add hr,Real.rpow_one,mul_left_comm R]
      exact mul_le_mul_of_nonneg_left h hr.le
  have hl' := hl.mul ((holAt_ratio hu ht).continuousAt.tendsto.norm.comp (punct_nhds D y))
  rw [zero_mul] at hl'
  apply hl'.congr
  intro p
  simp only [Function.comp_apply,Pi.div_apply,norm_div,he]
  have := norm_pos_iff.mpr (vals_ne u p.val)
  rw [div_mul_eq_mul_div,div_mul_div_cancel₀ this.ne']

/-- An adapted degree-one reference gives a *lower* marking on each
boundary-corrected power, even with irrational exponents. -/
private theorem lower_powers (hs : SNC Y.π D) (hw : ∀ p, 0 < w p)
    (hg : Presents D L B g (fun U v ↦ Adapted D U (length w v))) (d : ℕ) :
    ∃ f, Presents D (L ^ d) ((B * boundaryLine D) ^ d) f
      (fun U v ↦ TopIdentify.Lower D U (length (w ^ d) v)) := by
  obtain ⟨e,he⟩ := edge_frame hs
  refine ⟨fun p ↦ (g p / edgeValue D p.val)^d,fun y ↦ ?_⟩
  obtain ⟨U,u,v,ho,hy,hu,hv,hv'⟩ := hg y
  obtain ⟨t,ht⟩ := (Y.holLine cxPt (boundaryLine D)).exists_frame y
  obtain ⟨V,hV,hvo,hvy⟩ := mem_nhds_iff.mp ht.eventually
  let q := v * restrictUnit D t * (restrictUnit D e)⁻¹
  refine ⟨U ∩ V,(u*t)^d,q^d,ho.inter hvo,⟨hy,hvy⟩,?_,?_,?_⟩
  · intro z hz; rw [map_pow,map_mul]; exact ((hu z hz.1).mul (hV hz.2)).pow d
  · intro p hp
    have ht' : (restrictLine D (Y.holLine cxPt (boundaryLine D))).RegAt p (restrictUnit D t) :=
      (HolSheaf.map (offIncl D) (fun _ ↦ regAt_subtype_val)).regAt_lineMap (x := p) (hV hp.2)
    have he' : (restrictLine D (Y.holLine cxPt (boundaryLine D))).RegAt p (restrictUnit D e) :=
      (HolSheaf.map (offIncl D) (fun _ ↦ regAt_subtype_val)).regAt_lineMap (x := p) (he p).1
    have hq := ((hv p hp.1).1.mul ht').mul he'.inv
    rw [mul_inv_cancel_right] at hq
    refine ⟨hq.pow d,?_⟩
    simp only [q,Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply,Units.val_mul,map_mul,
      Pi.mul_apply,vals_inv,Pi.inv_apply,vals_restrict,(he p).2,(hv p hp.1).2,← mul_pow]
    rw [div_eq_mul_inv]; congr 1; ac_rfl
  · intro z hz hd
    obtain ⟨a⟩ := equation_exists hs.isCartier z
    have hl := reciprocal_zero hs hw hv' hz.1 hd (hV hz.2)
    refine ⟨a,0,1,zero_lt_one,zero_lt_one,?_⟩
    filter_upwards [hl.eventually_lt_const one_pos] with p hp
    rw [neg_zero,Real.rpow_zero,one_mul]
    have hq : (length (w ^ d) (q ^ d) p)⁻¹ =
        (‖edgeValue D p.val‖ / ‖vals t.val p.val‖ / length w v p) ^ d := by
      simp only [length,q,Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply,Units.val_mul,
        map_mul,Pi.mul_apply,vals_inv,Pi.inv_apply,vals_restrict,(he p).2,norm_pow,
        norm_mul,norm_inv,← mul_pow,← inv_pow,div_eq_mul_inv,mul_inv,inv_inv]
      congr 1; ring
    rw [hq]
    exact pow_le_one₀ (div_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (hw p).le)) hp.le

/-- A linear algebraic ceiling. The line in degree `d` only needs an
upper marking; the lower estimate is needed once on `B`. -/
theorem eff_ceiling [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π] (hs : SNC Y.π D)
    (hw : ∀ p, 0 < w p) (hb : Prolongs D L w B) {d : ℕ} {f : Off D → ℂ}
    (ha : Presents D (L ^ d) A f (fun U v ↦ Upper D U (length (w ^ d) v))) :
    Eff ((B * boundaryLine D) ^ d / A) := by
  obtain ⟨b,hb⟩ := lower_powers hs hw hb.choose_spec d
  obtain ⟨s,⟨hr,he⟩,_⟩ := TopIdentify.compare_lower hs (fun p ↦ pow_pos (hw p) d) ha hb
  obtain ⟨p⟩ := exists_off hs
  exact ProlongSection.eff _ hr (x := p.val) (by rw [he]; exact div_ne_zero (ha.ne p) (hb.ne p))
end Deng.MetricCocycle

open Analytic.Form Deng.SatSingular
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Deng.SmoothMetric
open private existsIntegral from OAI.NumberTheory.Transcendence.Geo.Kahler.ManifoldIntegral
open private mass_continuous from DengBaseVolume
open private simultaneous_generation from DengSatCollars
open scoped ComplexOrder
section Integration
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y] [CompactSpace Y]
  {m : ℕ} {α : Form Y}

private theorem integral_mono (hd : PureDim Y (m+1)) (τ σ : KForm Y)
    (h : ∀ {n : ℕ} (e : Analytic.Chart Y (Cn n)) (z : Cn n), z ∈ e.target → ∀ v,
      (flat (τ.form.eval e.symm z) v v).re ≤ (flat (σ.form.eval e.symm z) v v).re) :
    (manifoldIntegral (τ.form^(m+1))).re ≤ (manifoldIntegral (σ.form^(m+1))).re := by
  suffices g : 0 ≤ manifoldIntegral (σ.form^(m+1) - τ.form^(m+1)) by
    rw [map_sub,sub_nonneg] at g
    exact (Complex.le_def.mp g).1
  obtain ⟨ι,_,P,_,eq⟩ := (existsIntegral Y).choose_spec
  rw [manifoldIntegral,eq]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [chartIntegral_eq]
  refine localIntegral_nonneg (compact_chart _ (P i).compact (P i).sub).measurableSet ?_
  intro z hz
  have ht := image_chart _ (P i).sub hz
  rw [(P i).eval_cut _ ((P i).e.symm.smoothAt ht),map_smul,smul_eq_mul]
  apply mul_nonneg (Complex.nonneg_iff.mpr ⟨(P i).nonneg_q _,rfl⟩)
  rw [eval_sub,eval_pow _ _ (tests_chart _ ht),eval_pow _ _ (tests_chart _ ht),map_sub,sub_nonneg]
  exact eval_pow_mono hd τ σ ht _ (P i).paired (h _ _ ht)

/-- Monotonicity for the actual integrated top powers. The left hand
metric need not have a positive lower bound anywhere. -/
theorem mass_add_kform (hd : PureDim Y (m+1)) (ha : Curvature α) (hs : Semipositive α)
    (τ : KForm Y) : (manifoldIntegral (α^(m+1))).re ≤
      (manifoldIntegral ((α + τ.form)^(m+1))).re := by
  have ht := (mass_continuous ha τ.form (m+1)).tendsto 0
  simp only [Complex.ofReal_zero,zero_smul,add_zero] at ht
  refine le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  have pos (t : ℝ) (hp : 0 < t) : Strict (α + (t:ℂ) • τ.form) := by
    apply strict_of_cover (ha.add ((curvature_kform τ).smul t))
    intro y
    obtain ⟨n,e,he⟩ := CManifold.exists_dim y
    refine ⟨n,e,he,fun v hv ↦ ?_⟩
    rw [eval_add,flat_apply,map_add,Complex.add_re,← flat_apply,← flat_apply]
    exact add_pos_of_nonneg_of_pos (hs _ _ (e.map_source he) v hv)
      (posCone_of (((strict_kform τ).smul hp) e _ (e.map_source he)) v hv)
  have p : Strict (α + τ.form) := by simpa using pos 1 one_pos
  let σ : KForm Y := ⟨_,(ha.add (curvature_kform τ)).closed,fun e z hz ↦ p e z hz⟩
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t hp he
  let κ : KForm Y := ⟨_,(ha.add ((curvature_kform τ).smul t)).closed,fun e z hz ↦ pos t hp e z hz⟩
  refine integral_mono hd κ σ ?_
  intro n e z hz v
  by_cases hv : v = 0
  · simp [hv]
  dsimp only [κ,σ]
  rw [eval_add,eval_add,eval_smul,flat_apply,flat_apply,map_add,map_add,map_smul,smul_eq_mul,
    Complex.add_re,Complex.add_re,Complex.re_ofReal_mul]
  exact add_le_add_right (mul_le_of_le_one_left (posCone_of (τ.positive e hz) v hv).le
    (show t < 1 from he).le) _
end Integration

attribute [local instance] IsProjective.isProper
variable (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]

/-- Pay both for GAGA generation and for `E`, independently of the varying
line. The extra factor over `E` comes with its own positive metric. -/
theorem simultaneous_veryAmple (E : X.X.Line) :
    ∃ (H : X.X.Line) (τ : KForm X.ratPt), H.IsVeryAmple X.π ∧
      (frames (X.holLine cxPt (H/E))).HasMetric τ.form ∧ ∀ A : X.X.Line,
      (∃ α, (frames (X.holLine cxPt (A * E))).HasMetric α ∧ Semipositive α) →
      (H * A).IsVeryAmple X.π := by
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  let P := i.lineMap (PSpace.O1 _)
  have hv : P.IsVeryAmple X.π := ⟨ι,inferInstance,i,inferInstance,.refl _⟩
  obtain ⟨κ,hκ⟩ := FS.reference (ι := ι)
  let ω := kform X cxPt i κ
  obtain ⟨hi,hp⟩ := FS_properties X cxPt i hκ
  obtain ⟨a,gen⟩ := simultaneous_generation (τ := ω) hi hp
  obtain ⟨b,hb,hB⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((ample_of_very hv).eventually_isVeryAmple_mul (P ^ a * E) X.π)).exists
  have hpos : Strict ((↑(b+a) : ℂ) • ω.form) := by
    simpa using (strict_kform ω).smul (show (0:ℝ) < ↑(b+a) by positivity)
  have hm : (frames (X.holLine cxPt (P ^ (b+a)))).HasMetric ((↑(b+a) : ℂ) • ω.form) := by
    rw [map_pow]; exact metric_pow hp (b+a)
  let τ : KForm X.ratPt := ⟨_,hm.choose_spec.curvature.closed,fun e z hz ↦ hpos e z hz⟩
  refine ⟨P ^ b * (P ^ a * E),τ,hB,?_,?_⟩
  · rw [← mul_assoc,mul_div_cancel_right,← pow_add]; exact hm
  rintro A ⟨α,hα,hs⟩
  have hg : (P ^ a * (A * E)).GloballyGenerated := by
    apply gen_descent X cxPt
    rw [map_mul,map_pow]
    exact gen _ (weak_of_semipositive hα hs _)
  rw [mul_assoc,mul_assoc,mul_comm E]
  exact (hv.pow hb).mul_globallyGenerated hg
end Deng.SmoothMetric

#print axioms Deng.SmoothMetric.Morse.vanishing_ray
#print axioms Deng.SmoothMetric.Morse.slice_bound
#print axioms Deng.SmoothMetric.Morse.big_of_effective_ceiling
#print axioms Deng.MetricCocycle.eff_ceiling
#print axioms Deng.SmoothMetric.mass_add_kform
#print axioms Deng.SmoothMetric.simultaneous_veryAmple

/-! ## Uniform gluing for a filter of unrelated lines -/
namespace Deng.SatSingular
open TopologicalSpace Higgs.Plucker
open private resMap resMap_surj resMod_fp counit_resMap counit
  from OAI.NumberTheory.Vojta.Geometry.Numerical.RestrictionInequalities
open private closed_points finite_reg generated_an find_piece lift_germ eval_eq_of_pull
  from DengSatCollars
open private good_of_generated from DengSatSingular
attribute [local instance] IsProjective.isProper
variable {Z : SchFT ℂ} [IsProjective Z.π] {X : Scheme.{0}}
  {ℱ : Filter Z.X.Line} {K D : Set Z.X}

omit [IsProjective Z.π] in
/-- Unlike an argument with a chosen frame, the open `V` need not be shrunk
when the line varies. Surjectivity on this affine follows from QC and
stalkwise surjectivity of the pushed restriction map. -/
private theorem affine_lift (i : X ⟶ Z.X) [IsClosedImmersion i] {L : Z.X.Line}
    {V : Z.X.Opens} (hv : IsAffineOpen V) {s : X.Raw} (hs : (i.lineMap L).Reg s) :
    ∃ t, L.RegOn V t ∧ ∀ x : X, i x ∈ V → i.rawMap t x = s x := by
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  have hu := ((resMap i L).scheme_surjective_sec_iff L.fp.qc (resMod_fp i L).qc hv).mpr
    (fun x _ ↦ resMap_surj i L x)
  obtain ⟨u,hr,he⟩ := (i.map𝒪.isPush_counitMod (i.lineMap L).toMod).surj_raw V.isOpen
    (t := s) (fun x _ ↦ hs x)
  obtain ⟨t,ht⟩ := hu hr.sec
  refine ⟨t.extend,t.regOn_extend,fun x hx ↦ ?_⟩
  have eq : resMap i L (i x) (t.extend (i x)) = u (i x) := by
    rw [t.extend_of_mem hx]
    exact congrArg (fun w ↦ w (i x) ⟨hx⟩) ht
  rw [i.rawMap_apply,← counit_resMap i L,eq]
  exact he x hx

private abbrev tracePoints (F : Set Z.X) : Set Z.ratPt := {y | y.val.support ∈ F}

private def TraceOn (K : Set Z.X) (V : Z.X.Opens) (L : Z.X.Line) : Prop :=
  ∃ (m : ℕ) (s : Fin m → (HolSheaf Z.ratPt).Raw),
    (∀ y ∈ tracePoints (K ∩ V), RegularFamily (Z.holLine cxPt L) s y) ∧
    ∀ y ∈ tracePoints K, ∀ i, ∃ t, (Z.holLine cxPt L).RegAt y t ∧
      vals (s i) =ᶠ[𝓝[tracePoints (K ∩ V)] y] vals t

omit [IsProjective Z.π] in
private theorem affine_trace (i : X ⟶ Z.X) [IsClosedImmersion i] {L : Z.X.Line}
    {V : Z.X.Opens} (hv : IsAffineOpen V) (hK : K ⊆ Set.range i)
    (hg : (i.lineMap L).GloballyGenerated) : TraceOn K V L := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := QuasiCompact.compactSpace_of_compactSpace i
  obtain ⟨σ,_,s,g⟩ := hg.exists_generates
  let := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  choose t ht he using fun j ↦ affine_lift i hv (g.reg j)
  refine ⟨_,fun j ↦ (Z.π.anHolMap cxPt).rawMap (t (e.symm j)),fun y hy ↦
    ⟨fun j ↦ (Z.π.anHolMap cxPt).regAt_lineMap (ht (e.symm j) hy.2),?_⟩,?_⟩
  · obtain ⟨z,hz⟩ := hK hy.1
    obtain ⟨j,hj⟩ := g.exists_isUnit z
    refine ⟨e j,vals_isUnit.mp ?_⟩
    rw [Equiv.symm_apply_apply,vals_hol,y.val.eval_ne_zero_iff,← hz,← i.isUnit_rawMap,
      he j z (hz.symm ▸ hy.2)]
    exact hj
  intro y hy j
  obtain ⟨z,hz⟩ := hK hy
  obtain ⟨b,R,hr,hz',hb,hb'⟩ := lift_germ i (g.reg (e.symm j)) z
  have hyR : y.val.support ∈ R := hz ▸ hz'
  refine ⟨(Z.π.anHolMap cxPt).rawMap b,(Z.π.anHolMap cxPt).regAt_lineMap (hb _ hyR),?_⟩
  have ho : IsOpen (tracePoints R) := hr.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hyR)] with p hp hp'
  obtain ⟨w,hw⟩ := hK hp.1
  have eq := (he (e.symm j) w (hw.symm ▸ hp.2)).trans (hb' w (hw.symm ▸ hp')).symm
  rw [vals_hol,vals_hol,eval_eq_of_pull i w eq p hw]

/-- For each positive-dimensional point of the boundary it suffices to find
one closed subscheme through it. Its cost and its eventual set of good lines
can both depend on that point. Finite strata have no input at all. -/
def EdgeGeneration (D : Set Z.X) (ℱ : Filter Z.X.Line) : Prop :=
  ∀ x ∈ D, (closure {x}).Infinite → ∃ I : Z.X.IdealSheafData, x ∈ I.support ∧
    ∃ T : I.subscheme.Line, ∀ᶠ A in ℱ, (T * I.subschemeι.lineMap A).GloballyGenerated

private theorem trace_cost (h : EdgeGeneration D ℱ) (hk : IsClosed K) (hi : IsIrreducible K)
    (hs : K ⊆ D) {V : Z.X.Opens} (hv : IsAffineOpen V) :
    ∃ B : Z.X.Line, B.GloballyGenerated ∧ ∀ᶠ A in ℱ, TraceOn K V (B * A) := by
  rcases Set.finite_or_infinite K with hf|hf
  · refine ⟨1,LineBundle.globallyGenerated_one,.of_forall fun A ↦ ?_⟩
    obtain ⟨s,hr⟩ := finite_reg (Z.holLine cxPt (1 * A))
      (show (tracePoints K).Finite from hf.preimage Z.support_injective.injOn)
    exact ⟨1,fun _ ↦ s,fun y hy ↦ ⟨fun _ ↦ (hr y hy.1).1,0,(hr y hy.1).2⟩,
      fun y hy _ ↦ ⟨s,(hr y hy).1,EventuallyEq.rfl⟩⟩
  have hg := hi.isGenericPoint_genericPoint hk
  obtain ⟨I,hI,T,ht⟩ := h _ (hs hg.mem) (by rw [hg.def]; exact hf)
  have hK : K ⊆ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact fun _ hx ↦ (hg.specializes hx).mem_closed I.support.isClosed hI
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple Z.π
  obtain ⟨k,hk⟩ := ((hH.isAmple.pull_affine I.subschemeι).eventually_globallyGenerated_mul T⁻¹).exists
  refine ⟨H ^ k,hH.globallyGenerated.pow k,?_⟩
  filter_upwards [ht] with A ha
  apply affine_trace I.subschemeι hv hK
  have h' := hk.mul ha
  rw [mul_assoc,inv_mul_cancel_left] at h'
  rwa [map_mul,map_pow]

omit [IsProjective Z.π] in
private theorem trace_pole {B L : Z.X.Line} {t : Z.X.Raw} (ht : B.Reg t)
    {F : Set Z.X} (hK : F ∩ (Z.X.unitOpen t : Set Z.X) ⊆ K)
    (h : TraceOn K (Z.X.unitOpen t) L) :
    ∃ (m : ℕ) (s : Fin m → (HolSheaf Z.ratPt).Raw),
      (∀ y ∈ tracePoints F ∩ tracePoints (Z.X.unitOpen t),
        RegularFamily (Z.holLine cxPt (B * L)) s y) ∧
      ∀ y ∈ tracePoints K \ tracePoints (Z.X.unitOpen t), ∀ i,
        ∃ u, (Z.holLine cxPt (B * L)).RegAt y u ∧ ¬ IsUnit (u y) ∧
          vals (s i) =ᶠ[𝓝[tracePoints F ∩ tracePoints (Z.X.unitOpen t)] y] vals u := by
  obtain ⟨m,s,hr,htr⟩ := h
  let a := (Z.π.anHolMap cxPt).rawMap t
  have he (y : Z.ratPt) : IsUnit (a y) ↔ y.val.support ∈ Z.X.unitOpen t := by
    rw [← vals_isUnit,show a = (Z.π.anHolMap cxPt).rawMap t from rfl,vals_hol,
      y.val.eval_ne_zero_iff,ht.mem_unitOpen]
  have hsub : tracePoints F ∩ tracePoints (Z.X.unitOpen t) ⊆
      tracePoints (K ∩ (Z.X.unitOpen t : Set Z.X)) := fun _ hy ↦ ⟨hK hy,hy.2⟩
  rw [map_mul]
  refine ⟨m,fun i ↦ a * s i,fun y hy ↦
    ⟨fun i ↦ (holReg Z cxPt ht y).mul ((hr y (hsub hy)).1 i),?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := (hr y (hsub hy)).2
    exact ⟨i,((he y).mpr hy.2).mul hi⟩
  intro y hy i
  obtain ⟨u,hu,heq⟩ := htr y hy.1 i
  refine ⟨a * u,(holReg Z cxPt ht y).mul hu,
    fun h ↦ hy.2 ((he y).mp (isUnit_of_mul_isUnit_left (show IsUnit (a y * u y) from h))),?_⟩
  rw [map_mul,map_mul]
  exact EventuallyEq.rfl.mul (heq.filter_mono (nhdsWithin_mono _ hsub))

/-- Noetherian induction only intersects finitely many eventual sets.
The varying lines need not be powers and the generated restrictions need
not lift across a crossing. Only their values on the trace are used. -/
theorem EdgeGeneration.good_near (h : EdgeGeneration D ℱ) (hd : IsClosed D) :
    ∃ T : Z.X.Line, T.GloballyGenerated ∧ ∀ᶠ A in ℱ,
      ∃ (U : Set Z.ratPt) (ψ : Z.ratPt → ℝ), IsOpen U ∧
        (∀ y : Z.ratPt, y.val.support ∈ D → y ∈ U) ∧
        ∀ y ∈ U, Good (frames (Z.holLine cxPt (T * A))) ψ y := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  lift D to Closeds Z.X using hd
  revert h
  apply wellFounded_lt.induction D
  intro F ih h
  by_cases hne : (F : Set Z.X).Nonempty
  case neg =>
    exact ⟨1,LineBundle.globallyGenerated_one,.of_forall fun _ ↦
      ⟨∅,0,isOpen_empty,fun _ hy ↦ (hne ⟨_,hy⟩).elim,fun _ hy ↦ hy.elim⟩⟩
  obtain ⟨K,hK,hi,hk,V,hv,⟨p,hp,hp'⟩,hv'⟩ := find_piece F.isClosed hne
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple Z.π
  obtain ⟨b,_,t,ht,htp,ha,ht'⟩ := hH.isAmple.exists_unitOpen_le (U := ⟨V,hv⟩) hp'
  let G := Z.X.unitOpen t
  let J : Closeds Z.X := ⟨(F : Set Z.X) \ G,F.isClosed.sdiff G.isOpen⟩
  have hj : J < F := lt_of_le_not_ge (show J ≤ F from Set.sdiff_subset) (fun he ↦ (he hp).2 htp)
  obtain ⟨C,hC,hrec⟩ := ih J hj (fun x hx ↦ h x hx.1)
  obtain ⟨B,hB,htr⟩ := trace_cost h hK hi hk ha
  have hsub : (F : Set Z.X) ∩ (G : Set Z.X) ⊆ K := fun _ hz ↦ hv' ⟨hz.1,ht' hz.2⟩
  have hE := (hH.globallyGenerated.pow b).mul hB
  obtain ⟨τ,hτ⟩ := good_of_generated (generated_an hC)
  obtain ⟨ν,hν⟩ := good_of_generated (generated_an hE)
  refine ⟨C * (H ^ b * B),hC.mul hE,?_⟩
  filter_upwards [hrec,htr] with A hca hba
  obtain ⟨_,s,hr,hz⟩ := trace_pole ht hsub hba
  obtain ⟨W,ψ,hw,hw',hp⟩ := hca
  have ho : IsOpen (tracePoints (Z := Z) G) := G.isOpen.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  rw [mul_assoc,map_mul]
  rw [← mul_assoc] at hr hz
  refine extend_good_by_sections (closed_points F.isClosed) (closed_points hK) ho
    (fun _ hy ↦ hsub hy) hr hz hτ hw (fun y hy ↦ hw' y hy) (ψ := fun z ↦ ν z + ψ z) ?_
  intro y hy
  have hm := (hν y).mul (hp y hy)
  rw [← map_mul,mul_left_comm _ C,map_mul] at hm
  exact hm

/-- A componentwise algebraic test. There is no uniform exponent in this
hypothesis, nor do we need a test on components with finite support. -/
theorem EdgeGeneration.of_snc {ι : Type} {I : ι → Z.X.IdealSheafData}
    (hI : Z.π.SNC I) (hD : ∀ x ∈ D, ∃ j, x ∈ (I j).support)
    (h : ∀ j, ((I j).support : Set Z.X).Infinite → ∃ B : (I j).subscheme.Line,
      ∀ᶠ A in ℱ, ∃ q : ℕ, 0 < q ∧ ((B * (I j).subschemeι.lineMap A) ^ q).GloballyGenerated) :
    EdgeGeneration D ℱ := by
  intro x hx hinf
  obtain ⟨j,hj⟩ := hD x hx
  obtain ⟨B,hB⟩ := h j (hinf.mono (closure_minimal (Set.singleton_subset_iff.mpr hj)
    (I j).support.isClosed))
  have : Smooth (onComponent (I j)).π := (Scheme.Hom.smoothIdeal_iff.mp (hI.smoothIdeal_mem j)).1
  have := IsProjective.of_isClosedImmersion (I j).subschemeι
  have : IsProjective (onComponent (I j)).π := IsProjective.comp (I j).subschemeι Z.π
  obtain ⟨P,hP⟩ := simultaneous_twist_of_powers (onComponent (I j))
  refine ⟨I j,hj,P * B,?_⟩
  filter_upwards [hB] with A ha
  rw [mul_assoc]
  exact hP _ ha

#print axioms EdgeGeneration.good_near
#print axioms EdgeGeneration.of_snc
end Deng.SatSingular

/-! ## Ordinary marked degrees -/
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
    (W : WindowCompletion P.O)
variable {d m : ℕ} {A : W.T.X.Line}

/-- A condition on a neighbourhood of the boundary only. The neighbourhood
and its weight are allowed to vary with the marked line. -/
def HasEdgeMetric (L : W.T.X.Line) : Prop :=
  ∃ (U : Set W.T.ratPt) (ψ : W.T.ratPt → ℝ), IsOpen U ∧
    (∀ y : W.T.ratPt, y.val.support ∈ W.edge → y ∈ U) ∧
    ∀ y ∈ U, SatSingular.Good (frames (W.T.holLine cxPt L)) ψ y

/-- The analytic lower bound now concerns *very ample* lines. No tensor
compatibility, rationality of weights, or numerical comparison is needed. -/
theorem periodForm_veryAmple_lower (hp : Numerical.Pure W.T.π (m+1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : W.T.X.Line, ∃ Q : W.T.X.Line, Q.IsVeryAmple W.T.π ∧
      ∀ (d : ℕ) (A : W.T.X.Line), 0 < d → BasePower h W d A → HasEdgeMetric W (T * A) →
        (Q * A).IsVeryAmple W.T.π ∧ ∀ α, (frames (W.T.holLine cxPt (Q * A))).HasMetric α →
          c * (d:ℝ)^(m+1) ≤ (manifoldIntegral (α^(m+1))).re := by
  have hn : PureDim W.T.ratPt (m+1) := fun x ↦ hp _ ▸ W.T.π.hasDim_an x
  obtain ⟨c,hc,hbound⟩ := periodForm_twisted_mass_lower h W hn
  refine ⟨c,hc,fun T ↦ ?_⟩
  obtain ⟨B,_,hb⟩ := hbound T
  let E := boundaryLine W.edge * B
  obtain ⟨Q,ω,hq,hw,hgen⟩ := simultaneous_veryAmple W.T E
  refine ⟨Q,hq,?_⟩
  rintro d A hd ha ⟨U,ψ,ho,hu,hψ⟩
  have he := hb d A hd ha U ψ ho hu hψ
  dsimp only at he
  rw [mul_assoc] at he
  refine ⟨hgen A he.1,fun α hα ↦ ?_⟩
  obtain ⟨β,hβ,hs⟩ := he.1
  have hh := metric_mul hβ hw
  rw [← map_mul,show A * (boundaryLine W.edge * B) * (Q / E) = Q * A by
    rw [mul_assoc,mul_div_cancel, mul_comm]] at hh
  rw [metric_mass_eq hα hh (m+1)]
  exact (he.2 β hβ).trans (mass_add_kform hn hβ.choose_spec.curvature hs ω)

/-- Compare two unrelated marked degrees after passing to their common
multiple. Only one of the two markings has to be two-sided. -/
theorem marked_ceiling {k : ℕ} {B : W.T.X.Line} (hk : 0 < k) (hb : BasePower h W k B)
    (ha : UpperModel h W d A) : Eff ((B * boundaryLine W.edge) ^ d / A ^ k) := by
  obtain ⟨g,hg⟩ := Restriction.UpperPower.pow h W (i := d) (U := A) ha hk
  rw [Nat.mul_comm d k,pow_mul,pow_mul] at hg
  exact eff_ceiling W.snc (fun p ↦ pow_pos (baseWeight_pos h W p) k) hb hg

/-- A fixed very ample ceiling for the *whole* set of marked lines whose
`Q`-twist is very ample. A reference in any positive degree suffices. -/
theorem marked_test_ceiling {k : ℕ} {B Q : W.T.X.Line} (hk : 0 < k) (hb : BasePower h W k B)
    (hq : Q.IsVeryAmple W.T.π) : ∃ R : W.T.X.Line, R.IsVeryAmple W.T.π ∧
      ∀ (d : ℕ) (A : W.T.X.Line), 0 < d → UpperModel h W d A → (Q * A).IsVeryAmple W.T.π →
        Eff (R ^ d / (Q * A * Q ^ d)) := by
  let U := (B * boundaryLine W.edge) * Q ^ k
  obtain ⟨r,hr,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((ample_of_very hq).eventually_isVeryAmple_mul (U * Q)⁻¹ W.T.π)).exists
  let R := Q ^ r
  have hR : Eff (R / (U * Q)) := ht.globallyGenerated.eff
  refine ⟨R,hq.pow hr,fun d A hd ha hv ↦ ?_⟩
  have he := marked_ceiling h W hk hb ha
  have he' : Eff ((B * boundaryLine W.edge) ^ d * Q ^ k / (Q * A)) := by
    convert he.mul (hv.globallyGenerated.eff.pow (k-1)) using 1
    rw [div_eq_iff_eq_mul,mul_assoc,← pow_succ,Nat.sub_add_cancel hk,mul_pow Q,
      mul_comm (Q^k),← mul_assoc,div_mul_cancel]
  have hU : Eff (U ^ d / (Q * A)) := by
    have h' := he'.mul ((hq.globallyGenerated.eff.pow k).pow (d-1))
    rw [div_mul_eq_mul_div,mul_assoc,← pow_succ',Nat.sub_add_cancel hd,← mul_pow] at h'
    exact h'
  have e := (hR.pow d).mul hU
  rw [div_pow,mul_pow U,mul_comm (U^d),← div_div,← mul_div_assoc,div_mul_cancel,
    div_div,mul_comm (Q^d)] at e
  exact e

/-- The normalized leading coefficient of the perturbed line only needs
to beat a fixed multiple of `d^m`, in dimension `m+1`. The reference is
chosen internally, even when there is no marking at all in degree one. -/
theorem marked_morse_threshold (hp : Numerical.Pure W.T.π (m+1)) {Q : W.T.X.Line}
    (hq : Q.IsVeryAmple W.T.π) : ∃ K : ℤ, 0 < K ∧
      ∀ (d : ℕ) (A : W.T.X.Line), 0 < d → BasePower h W d A → (Q * A).IsVeryAmple W.T.π →
        ∀ μ, Leading (m+1) (fun n => hd W.T.π ((Q * A) ^ n)) μ → (d:ℤ)^m * K < μ → Big A := by
  by_cases ex : ∃ (k : ℕ) (B : W.T.X.Line), 0 < k ∧ BasePower h W k B
  · obtain ⟨k,B,hk,hb⟩ := ex
    obtain ⟨R,hr,bound⟩ := marked_test_ceiling h W hk hb hq
    obtain ⟨ρ,hρ⟩ := Morse.leading hp hr
    refine ⟨max ρ 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun d A hd ha hv μ hμ hgt ↦ ?_⟩
    have he := bound d A hd (ha.upperModel h W) hv
    have hbig := Morse.big_of_effective_ceiling hp hv hq hd he hρ hμ
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)) hgt)
    rwa [mul_div_cancel_left] at hbig
  · exact ⟨1,one_pos,fun d A hd ha ↦ (ex ⟨d,A,hd,ha⟩).elim⟩

/-- **Local calibration**. After `T`, we exhibit just one `Q` and a positive
threshold `ε`. For any one eligible positive degree and *any one* metric,
the displayed inequality implies bigness of the original marked line.
In particular, neither a uniform Chern/Hilbert constant nor an unbounded
subsequence is part of this implication. -/
theorem periodForm_comparison (hp : Numerical.Pure W.T.π (m+1)) (T : W.T.X.Line) :
    ∃ Q : W.T.X.Line, Q.IsVeryAmple W.T.π ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (d : ℕ) (A : W.T.X.Line), 0 < d → BasePower h W d A → HasEdgeMetric W (T * A) →
        (Q * A).IsVeryAmple W.T.π ∧ ∀ μ, Leading (m+1) (fun n => hd W.T.π ((Q * A) ^ n)) μ →
          ∀ α, (frames (W.T.holLine cxPt (Q * A))).HasMetric α →
            0 < (manifoldIntegral (α^(m+1))).re ∧
            ((manifoldIntegral (α^(m+1))).re < ε * d * μ → Big A) := by
  obtain ⟨c,hc,hc'⟩ := periodForm_veryAmple_lower h W hp
  obtain ⟨Q,hq,ht⟩ := hc' T
  obtain ⟨K,hK,hm⟩ := marked_morse_threshold h W hp hq
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  refine ⟨Q,hq,c / K,div_pos hc hK',fun d A hd ha hs ↦ ?_⟩
  obtain ⟨hv,hg⟩ := ht d A hd ha hs
  refine ⟨hv,fun μ hμ α hα ↦ ⟨lt_of_lt_of_le (by positivity) (hg α hα),
    fun hl ↦ hm d A hd ha hv μ hμ ?_⟩⟩
  have hgt := (hg α hα).trans_lt hl
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have e : (c / K * d) * ((d:ℝ)^m * K) = c * (d:ℝ)^(m+1) := by
    rw [pow_succ]; field_simp
  rw [← e] at hgt
  exact_mod_cast (lt_of_mul_lt_mul_left hgt (by positivity : 0 ≤ c / K * d))

/-- In the presence of a uniform volume comparison the only remaining
condition in large degree is a good weight near the boundary, with one
fixed twist `T`. We do not have to choose a family of markings in advance. -/
theorem eventually_big_of_edgeMetric (hp : Numerical.Pure W.T.π (m+1))
    (cmp : VeryAmpleVolumeBound W.T (m+1)) (T : W.T.X.Line) :
    ∀ᶠ d : ℕ in atTop, ∀ A : W.T.X.Line, BasePower h W d A → HasEdgeMetric W (T * A) → Big A := by
  obtain ⟨Q,_,ε,hε,test⟩ := periodForm_comparison h W hp T
  obtain ⟨C,hC,hcmp⟩ := cmp
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C/ε))] with d hd hgt
  intro A ha hs
  obtain ⟨hv,hbig⟩ := test d A hd ha hs
  obtain ⟨μ,hμ⟩ := Morse.leading hp hv
  obtain ⟨α,hα,hl⟩ := hcmp _ hv μ hμ
  obtain ⟨hpos,hb⟩ := hbig μ hμ α hα
  have hu := pos_of_mul_pos_right (hpos.trans_le hl) hC.le
  exact hb (hl.trans_lt (mul_lt_mul_of_pos_right
    (by rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp hgt) hu))

/-- Only one successful comparison is used. In the sequential form the
factor need not be bounded: sublinear growth along the marked degrees
suffices. Neither `Q` nor the subsequence must be given in advance. -/
theorem baseBig_of_sublinear_comparison (hp : Numerical.Pure W.T.π (m+1)) (T : W.T.X.Line) :
    ∃ Q : W.T.X.Line, Q.IsVeryAmple W.T.π ∧
      (∀ (d : ℕ) (A : W.T.X.Line), 0 < d → BasePower h W d A → HasEdgeMetric W (T * A) →
        (Q * A).IsVeryAmple W.T.π) ∧
      ∀ δ : ℕ → ℝ, Tendsto (fun d : ℕ => δ d / d) atTop (𝓝 0) →
        (∃ᶠ d : ℕ in atTop, ∃ A : W.T.X.Line, BasePower h W d A ∧ HasEdgeMetric W (T * A) ∧
          ∃ μ, Leading (m+1) (fun n => hd W.T.π ((Q * A) ^ n)) μ ∧
          ∃ α, (frames (W.T.holLine cxPt (Q * A))).HasMetric α ∧
            (manifoldIntegral (α^(m+1))).re ≤ δ d * μ) → BaseBig h W := by
  obtain ⟨Q,hq,ε,hε,test⟩ := periodForm_comparison h W hp T
  refine ⟨Q,hq,fun d A hd ha hs ↦ (test d A hd ha hs).1,fun δ hδ hc ↦ ?_⟩
  obtain ⟨d,⟨A,ha,hs,μ,hμ,α,hα,hl⟩,hd,ht⟩ := (hc.and_eventually
    ((eventually_gt_atTop (0:ℕ)).and (hδ.eventually_lt_const hε))).exists
  obtain ⟨hpos,hb⟩ := (test d A hd ha hs).2 μ hμ α hα
  have hu : 0 ≤ μ := hμ.nonneg (.of_forall fun _ ↦ hd_nonneg ..)
  have hum : 0 < (μ:ℝ) := lt_of_le_of_ne (by exact_mod_cast hu) (by
    intro e; rw [← e,mul_zero] at hl; exact hpos.not_ge hl)
  exact ⟨d,A,hd,ha,hb (hl.trans_lt (mul_lt_mul_of_pos_right
    ((div_lt_iff₀ (by positivity : 0 < (d:ℝ))).mp ht) hum))⟩

/-- The uniform volume bound implies bigness on an arbitrary unbounded
set of ordinary marked degrees admitting a fixed boundary twist. -/
theorem baseBig_of_edgeMetrics (hp : Numerical.Pure W.T.π (m+1))
    (cmp : VeryAmpleVolumeBound W.T (m+1)) {T : W.T.X.Line}
    (hc : ∃ᶠ d : ℕ in atTop, ∃ A : W.T.X.Line, BasePower h W d A ∧ HasEdgeMetric W (T * A)) :
    BaseBig h W := by
  obtain ⟨d,⟨A,ha,hs⟩,hd,hb⟩ := (hc.and_eventually ((eventually_gt_atTop (0:ℕ)).and
    (eventually_big_of_edgeMetric h W hp cmp T))).exists
  exact ⟨d,A,hd,ha,hb A ha hs⟩

#print axioms HasEdgeMetric
#print axioms periodForm_veryAmple_lower
#print axioms marked_ceiling
#print axioms marked_test_ceiling
#print axioms marked_morse_threshold
#print axioms periodForm_comparison
#print axioms eventually_big_of_edgeMetric
#print axioms baseBig_of_sublinear_comparison
#print axioms baseBig_of_edgeMetrics

/-! ## Tests on a cofinal family of marked lines -/
variable {ℱ : Filter ℕ} {N : ℕ → W.T.X.Line}

/-- On a filter of actual marked lines, the component generation test is
precisely the obstruction to making the family very ample with a fixed twist.
This says nothing about the degree growth of those embeddings. -/
theorem edgeGeneration_iff_twist (hp : Numerical.Pure W.T.π (m+1)) (hf : ℱ ≤ atTop)
    (hn : ∀ᶠ d in ℱ, BasePower h W d (N d)) :
    EdgeGeneration W.edge (Filter.map N ℱ) ↔
      ∃ Q : W.T.X.Line, Q.IsVeryAmple W.T.π ∧ ∀ᶠ d in ℱ, (Q * N d).IsVeryAmple W.T.π := by
  constructor
  · intro hg
    obtain ⟨T,_,ht⟩ := hg.good_near W.snc.isClosed
    have hs : ∀ᶠ d in ℱ, HasEdgeMetric W (T * N d) := eventually_map.mp ht
    obtain ⟨_,_,hQ⟩ := periodForm_veryAmple_lower h W hp
    obtain ⟨Q,hq,test⟩ := hQ T
    refine ⟨Q,hq,?_⟩
    filter_upwards [hn,hs,(eventually_gt_atTop (0:ℕ)).filter_mono hf] with d hd he hpos
    exact (test d (N d) hpos hd he).1
  · rintro ⟨Q,_,hq⟩ x hx _
    let I := boundaryIdeal W.edge
    have hI : x ∈ I.support := by
      change x ∈ ((boundaryIdeal W.edge).support : Set W.T.X)
      rwa [coe_support_boundaryIdeal,W.snc.isClosed.closure_eq]
    refine ⟨I,hI,I.subschemeι.lineMap Q,eventually_map.mpr ?_⟩
    filter_upwards [hq] with d hd
    rw [← map_mul]
    exact hd.globallyGenerated.pull _

/-- Along an arbitrary cofinal filter it suffices for the normalized
Chern/Hilbert ratio to come arbitrarily close to zero after division by `d`.
There is no comparison input on the other very ample lines of the model. -/
theorem baseBig_of_component_sublinear (hp : Numerical.Pure W.T.π (m+1)) (hf : ℱ ≤ atTop)
    (hn : ∀ᶠ d in ℱ, BasePower h W d (N d)) (hg : EdgeGeneration W.edge (Filter.map N ℱ)) :
    ∃ Q : W.T.X.Line, Q.IsVeryAmple W.T.π ∧ (∀ᶠ d in ℱ, (Q * N d).IsVeryAmple W.T.π) ∧
      ((∀ c : ℝ, 0 < c → ∃ᶠ d in ℱ, ∃ μ, Leading (m+1) (fun n => hd W.T.π ((Q * N d) ^ n)) μ ∧
          ∃ α, (frames (W.T.holLine cxPt (Q * N d))).HasMetric α ∧
            (manifoldIntegral (α^(m+1))).re < c * d * μ) → BaseBig h W) := by
  obtain ⟨T,_,ht⟩ := hg.good_near W.snc.isClosed
  have hs : ∀ᶠ d in ℱ, HasEdgeMetric W (T * N d) := eventually_map.mp ht
  obtain ⟨Q,hq,ε,hε,test⟩ := periodForm_comparison h W hp T
  have hh := (hn.and hs).and ((eventually_gt_atTop (0:ℕ)).filter_mono hf)
  refine ⟨Q,hq,hh.mono (fun d h' ↦ (test d _ h'.2 h'.1.1 h'.1.2).1),fun cmp ↦ ?_⟩
  obtain ⟨d,⟨μ,hμ,α,hα,hl⟩,⟨hd,he⟩,hp'⟩ := ((cmp ε hε).and_eventually hh).exists
  exact ⟨d,N d,hp',hd,((test d _ hp' hd he).2 μ hμ α hα).2 hl⟩

/-- A global one-sided comparison implies the result from component generation
on any cofinal filter. Neither a collar nor a metric is an input here. -/
theorem baseBig_of_component_generation [ℱ.NeBot] (hp : Numerical.Pure W.T.π (m+1))
    (cmp : VeryAmpleVolumeBound W.T (m+1)) (hf : ℱ ≤ atTop)
    (hn : ∀ᶠ d in ℱ, BasePower h W d (N d)) (hg : EdgeGeneration W.edge (Filter.map N ℱ)) :
    BaseBig h W := by
  obtain ⟨T,_,ht⟩ := hg.good_near W.snc.isClosed
  have hs : ∀ᶠ d in ℱ, HasEdgeMetric W (T * N d) := eventually_map.mp ht
  obtain ⟨d,⟨hd,he⟩,hp',hb⟩ := ((hn.and hs).and (((eventually_gt_atTop (0:ℕ)).and
    (eventually_big_of_edgeMetric h W hp cmp T)).filter_mono hf)).exists
  exact ⟨d,N d,hp',hd,hb _ hd he⟩

/-- The estimate supplies all markings. For any cofinal filter passing the
component test we construct the embedding twist, two positive allowances, and
the actual cut and metric data. One comparison (even with an additive error)
in the resulting eventual set suffices. No asymptotic Hilbert input is used. -/
theorem baseEstimate_slice_test (hp : Numerical.Pure W.T.π (m+1)) (he : BaseEstimate h W) :
    ∃ N : ℕ → W.T.X.Line, (∀ d, BasePower h W d (N d)) ∧
      ∀ ℱ : Filter ℕ, ℱ ≤ atTop → EdgeGeneration W.edge (Filter.map N ℱ) →
        ∃ Q : W.T.X.Line, Q.IsVeryAmple W.T.π ∧ ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
          ∀ᶠ d in ℱ, (Q * N d).IsVeryAmple W.T.π ∧
            (∃ t, Morse.SliceCount W.T.π (Q * N d) (m+1) t) ∧
            (∃ α, (frames (W.T.holLine cxPt (Q * N d))).HasMetric α) ∧
            ∀ t, Morse.SliceCount W.T.π (Q * N d) (m+1) t →
            ∀ α, (frames (W.T.holLine cxPt (Q * N d))).HasMetric α →
              2 * c * (d:ℝ)^(m+1) ≤ (manifoldIntegral (α^(m+1))).re ∧
              ((manifoldIntegral (α^(m+1))).re < ε * d * t + c * (d:ℝ)^(m+1) →
                Big (N d) ∧ BaseBig h W) := by
  obtain ⟨N,hn,_⟩ := baseFamily h W he
  refine ⟨N,hn,fun ℱ hf hg ↦ ?_⟩
  obtain ⟨T,_,ht⟩ := hg.good_near W.snc.isClosed
  have hs : ∀ᶠ d in ℱ, HasEdgeMetric W (T * N d) := eventually_map.mp ht
  obtain ⟨C,hC,hQ⟩ := periodForm_veryAmple_lower h W hp
  obtain ⟨Q,hq,test⟩ := hQ T
  obtain ⟨K,hK,threshold⟩ := marked_morse_threshold h W hp hq
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  let c := C / 2
  have hc : 0 < c := half_pos hC
  refine ⟨Q,hq,c / K,c,div_pos hc hk,hc,?_⟩
  filter_upwards [hs,(eventually_gt_atTop (0:ℕ)).filter_mono hf] with d hd hd'
  obtain ⟨hv,hl⟩ := test d _ hd' (hn d) hd
  obtain ⟨β,_,hb⟩ := (frames (W.T.holLine cxPt (Q * N d))).metric
  refine ⟨hv,Morse.exists_sliceCount hp hv,⟨β,hb⟩,fun t hcut α hα ↦ ?_⟩
  have hu : 2 * c * (d:ℝ)^(m+1) ≤ (manifoldIntegral (α^(m+1))).re := by
    rw [show 2 * c = C by unfold c; ring]; exact hl α hα
  refine ⟨hu,fun hcmp ↦ ?_⟩
  have hlt : c * (d:ℝ)^(m+1) < c / K * d * t := by linarith only [hu,hcmp]
  have e : c / K * d * ((d:ℝ)^m * K) = c * (d:ℝ)^(m+1) := by
    rw [pow_succ]; field_simp
  rw [← e] at hlt
  have hgt : (d:ℤ)^m * K < (t:ℤ) := by
    exact_mod_cast (lt_of_mul_lt_mul_left hlt (by positivity : 0 ≤ c / K * d))
  have hbig := threshold d _ hd' (hn d) hv _ (hcut.leading hv) hgt
  exact ⟨hbig,d,N d,hd',hn d,hbig⟩

#print axioms baseEstimate_slice_test
#print axioms edgeGeneration_iff_twist
#print axioms baseBig_of_component_sublinear
#print axioms baseBig_of_component_generation
end SelectedFrame.GriffithsPatch
end Positive.Active
end
