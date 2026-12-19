import DengGraphWeightStalk
import DengGraphWeightGlue
import DengPositiveMetricTwist
import DengSliceComparison

/-! # Marked Griffiths powers in the zero-weight graded stalk

The compact line is fixed before the local rings are considered. On that
same line, the upper growth read off from the projected metric already
recovers an adapted marking: the comparison is a global regular function,
nonzero somewhere, on an integral projective model. No such assertion is
made for an arbitrary boundary twist or for a different compact line.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.MetricCocycle
open private unit_of_regular from DengTopMetricFrame

/-- For *the same* compact representative, a one-sided marking cannot
introduce zeros at infinity relative to an adapted one. Only the compact
frames are changed; the comparison function in the conclusion is `g`. -/
theorem Presents.adapted_of_upper_same {Y : SchFT ℂ} [Smooth Y.π] [IsProjective Y.π]
    [IsIntegral Y.X] {D : Set Y.X} {L : HolLine (Off D)} {w : Off D → ℝ}
    {N : Y.X.Line} {f g : Off D → ℂ} (hD : SNC Y.π D) (hw : ∀ p, 0 < w p)
    (hf : Presents D L N f (fun U v ↦ Adapted D U (length w v)))
    (hg : Presents D L N g (fun U v ↦ Upper D U (length w v))) :
    Presents D L N g (fun U v ↦ Adapted D U (length w v)) := by
  obtain ⟨s,⟨hs,he⟩,-⟩ := Presents.compare hD hw hg hf
  rw [div_self'] at hs
  obtain ⟨t,ht,et⟩ := ProlongSection.descend 1 s hs
  obtain ⟨p⟩ := exists_off hD
  have hp : IsUnit (t p.val.val.support) := by
    rw [← p.val.val.eval_ne_zero_iff,← vals_hol Y cxPt,et,he]
    exact div_ne_zero (hg.ne p) (hf.ne p)
  have hu (z : Y.ratPt) : IsUnit (s z) := by
    rw [← vals_isUnit,← et,vals_hol,z.val.eval_ne_zero_iff]
    exact unit_of_regular (Y := Y) ht ((ht _).atGen_ne_zero hp) _
  let b := LineBundle.unitize s
  have eb (z : Y.ratPt) : vals b.val z = vals s z :=
    congrArg (fun x ↦ HolRing.value x) (LineBundle.unitize_apply (hu z))
  rw [map_one] at hs
  intro y
  obtain ⟨U,u,v,ho,hy,hU,hv,ha⟩ := hf y
  refine ⟨U,u * b⁻¹,v,ho,hy,fun z hz ↦ ?_,fun q hq ↦ ⟨(hv q hq).1,?_⟩,ha⟩
  · have hb : (1 : HolLine Y.ratPt).RegAt z b := (hs z).unitize (hu z)
    simpa only [Units.val_mul,inv_one,mul_one] using (hU z hz).mul hb.inv
  · rw [(hv q hq).2,Units.val_mul,map_mul,Pi.mul_apply,vals_inv,Pi.inv_apply,eb,he]
    have hn := hg.ne q
    have hm := hf.ne q
    field_simp

end Positive.Active.Deng.MetricCocycle

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle Deng.AlgebraicBlocks
open scoped Deng.FilteredReadings
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V}

namespace SelectedFrame.Restriction
variable (r : F.Restriction) (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O) {A : SchFT ℂ} {π : A ⟶ P.O}
    {m : ℕ} (T : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "Δ" => T.boundary.divisor
local notation "P₊" => r.positiveLine h T
local notation "w₊" => r.positiveWeight h T
local notation "Ω" => Off Δ

/-- One comparison function for every centre. `Presents` keeps both actual
units and the equality `v(p) = g(p) u(p)` on each punctured open. -/
def GradeMarking (n : ℕ) (N : T.Z.X.Line) (g : Ω → ℂ) : Prop :=
  Presents Δ ((P₊)^n) N g (fun U v ↦ ∀ y ∈ U,
    ∃ hw : (r.gradeReadings h T n U).Weight (r.gradeReading h T n U v.val) y,
      Function.Injective (FilteredReadings.line hw))

/-- Read back the upper estimate from the norm in the graded stalk.
This direction works in all degrees, with no comparison line. -/
theorem GradeMarking.upper {n : ℕ} {N : T.Z.X.Line} {g : Ω → ℂ}
    (hr : r.GradeMarking h W T n N g) :
    Presents Δ ((P₊)^n) N g (fun U v ↦ Upper Δ U (MetricCocycle.length ((w₊)^n) v)) := by
  intro z
  obtain ⟨U,u,v,ho,hz,hu,hv,hw⟩ := hr z
  refine ⟨U,u,v,ho,hz,hu,hv,fun y hy _ a ↦ ?_⟩
  obtain ⟨hs,-⟩ := hw y hy
  apply (Slow.off_restrict_iff a (ho.mem_nhds hy) _).mpr
  simpa only [gradeReading_length] using hs.2.self_of_nhds a

attribute [local instance] holLineStalkModule

/-- The very same `g`, not a new choice from a prolongation, determines the
map on the actual analytified line stalk. The representing germ is specified
for every regular section; uniqueness refers to maps with this marking. -/
theorem GradeMarking.stalk {n : ℕ} {N : T.Z.X.Line} {g : Ω → ℂ}
    (hr : r.GradeMarking h W T n N g) (y : T.Z.ratPt) :
    ∃! B : (T.Z.holLine cxPt N).toMod y →ₗ[HolOs y] (r.gradeReadings h T n Set.univ).stalk y,
      Function.Injective B ∧ ∀ t : (HolSheaf T.Z.ratPt).Raw, (T.Z.holLine cxPt N).RegAt y t →
        (B (t y)).val = ↑(r.gradeMarked h T n g t) :=
  r.gradeStalk_presents h T n (hr.upper r h W T) y

/-- On the given even-degree model, the marking of the projected stalk
and the adapted marking can be taken literally equal, not just isomorphic. -/
theorem gradeMarking_iff_adapted {k : ℕ} {N : T.Z.X.Line}
    (hm : r.MarkedTop h W T (2*k) N) (g : Ω → ℂ) :
    r.GradeMarking h W T (2*k) N g ↔
      Presents Δ ((P₊)^(2*k)) N g (fun U v ↦ Adapted Δ U (MetricCocycle.length ((w₊)^(2*k)) v)) := by
  constructor
  · intro hr
    obtain ⟨_,hf⟩ := (r.markedTop_iff_positive h W T k N).mp hm
    exact Presents.adapted_of_upper_same (w := (w₊)^(2*k)) T.active_snc
      (fun p ↦ pow_pos (r.positiveWeight_pos h T p) (2*k)) hf (hr.upper r h W T)
  · intro hg z
    obtain ⟨U,u,v,ho,hz,hu,hv,ha⟩ := hg z
    refine ⟨U,u,v,ho,hz,hu,hv,fun y hy ↦ ?_⟩
    have hw := r.gradeReading_weight h T (2*k) (v := v) ho hy (fun p hp ↦ (hv p hp).1)
      (fun x hx hd a ↦ (ha x hx hd a).1)
    exact ⟨hw,FilteredReadings.line_injective hw T.active_snc ho hy
      (Eventually.of_forall fun p ↦ r.gradeReading_ne h T (2*k) p v)⟩

/-- The untwisted compact line carries the stalk injection. Its effective
boundary modifications are asserted only to have lower frames. -/
structure GradeWeightFrames (n : ℕ) (N : T.Z.X.Line) : Prop where
  marked : r.MarkedTop h W T n N
  positive : Prolongs Δ ((P₊)^n) ((w₊)^n) N
  lower : ∀ d : ℕ, LowerFrames Δ ((P₊)^n) ((w₊)^n) (T.Z.holLine cxPt (N * boundaryLine Δ ^ d))
  reading : ∃ g : Ω → ℂ, (∀ p, g p ≠ 0) ∧
    Presents Δ ((P₊)^n) N g (fun U v ↦ Adapted Δ U (MetricCocycle.length ((w₊)^n) v)) ∧
    r.GradeMarking h W T n N g

/-- The gauge constructs the model; no extension is supplied. -/
theorem gradeReading_of_gauge (hg : r.griffithsLogGauge h T) (k : ℕ) :
    ∃ N, r.GradeWeightFrames h W T (2*k) N := by
  obtain ⟨N,hm,hp,hl⟩ := r.positive_frames_of_gauge h W T hg k
  obtain ⟨g,hg',hr⟩ := r.gradeReading_prolongs h T (2*k) hp
  exact ⟨N,hm,hp,hl,g,hg',(r.gradeMarking_iff_adapted h W T hm g).mp hr,hr⟩

/-- Keep the precise line and exponent of a source giving the full marking. -/
theorem gradeReading_of_markedTop {n : ℕ} {N : T.Z.X.Line}
    (hm : r.MarkedTop h W T n N) (he : Even n) : r.GradeWeightFrames h W T n N := by
  obtain ⟨k,rfl⟩ := even_iff_exists_two_mul.mp he
  have hp := (r.markedTop_iff_positive h W T k N).mp hm
  obtain ⟨g,hg,hr⟩ := r.gradeReading_prolongs h T (2*k) hp
  exact ⟨hm,hp,lowerFrames_boundary_pow T.active_snc hp,g,hg,
    (r.gradeMarking_iff_adapted h W T hm g).mp hr,hr⟩

private theorem phase_pow {t u c v : ℂ} (e : t * u^2 = c^2 * v^2) (k : ℕ) (f : ℂ) :
    t^k * f * u^(2*k) = c^(2*k) * v^(2*k) * f := by
  rw [mul_right_comm,pow_mul,← mul_pow,e,mul_pow,pow_mul,pow_mul]

/-- A given full marking can be retained, including its phase. The new
scalar is forced by the normalized graph frames, without a choice of sign.
The compact algebraic line does not change. -/
theorem gradeMarking_normalized {k : ℕ} {N : T.Z.X.Line} {f₀ : Ω → ℂ}
    (hf : Presents Δ (r.griffithsLine h T ^ (2*k)) N f₀
      (fun U v ↦ Adapted Δ U (MetricCocycle.length (r.resolvedWeight h W T ^ (2*k)) v))) :
    ∃! g : Ω → ℂ, r.GradeMarking h W T (2*k) N g ∧
      ∀ (I : r.ResolvedPluckerChart h T) (p : Ω), p.val ∈ I.domain →
        g p * vals ((r.griffithsCocycle h T).frame I).val p ^ (2*k) =
          I.flatScale ^ (2*k) * vals ((r.positiveCocycle h T).frame I).val p ^ (2*k) * f₀ p := by
  obtain ⟨t,ht,he,hs⟩ := r.griffiths_positive_square_frames h W T
  have ht' : LineBundle.principal (HolSheaf Ω) (t^k) * r.griffithsLine h T ^ (2*k) =
      (P₊) ^ (2*k) := by rw [map_pow,pow_mul,← mul_pow,ht,pow_mul]
  have he' (p : Ω) : ‖vals (t^k).val p‖ * ((w₊)^(2*k)) p =
      (r.resolvedWeight h W T ^ (2*k)) p := by
    rw [Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply,norm_pow,Pi.pow_apply,Pi.pow_apply,
      pow_mul,← mul_pow,he,pow_mul]
  have hg := IsometricLine.presents ht' he' (P := Adapted Δ) hf
  have heq (I : r.ResolvedPluckerChart h T) (p : Ω) (hi : p.val ∈ I.domain) :
      (vals (t^k).val * f₀) p * vals ((r.griffithsCocycle h T).frame I).val p ^ (2*k) =
        I.flatScale ^ (2*k) * vals ((r.positiveCocycle h T).frame I).val p ^ (2*k) * f₀ p := by
    have ep : vals (t^k).val p = vals t.val p ^ k := by
      rw [Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply]
    exact congrArg (fun z ↦ z * f₀ p * vals ((r.griffithsCocycle h T).frame I).val p ^ (2*k))
      ep |>.trans (phase_pow (hs I p hi) k (f₀ p))
  refine ⟨vals (t^k).val * f₀,⟨(r.gradeMarking_iff_adapted h W T (k := k) (N := N)
    ⟨f₀,hf⟩ _).mpr hg,heq⟩,?_⟩
  rintro g ⟨_,e⟩
  funext p
  obtain ⟨I,hi⟩ := (r.griffithsCocycle h T).cover p
  exact mul_right_cancel₀ (pow_ne_zero (2*k) (vals_ne ((r.griffithsCocycle h T).frame I) p))
    ((e I p hi).trans (heq I p hi).symm)

end SelectedFrame.Restriction

open Deng.SmoothMetric Deng.SatSingular OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  FinitePatch.ne FinitePatch.irr IsProjective.isProper

namespace SelectedFrame.GriffithsPatch
variable (h : PureFrameGrading.Compatible b G F.A F.q) (W : WindowCompletion P.O)
    {d : ℕ} {A : W.T.X.Line}

/-- Test only the restrictions of the chosen line to reduced irreducible
positive-dimensional boundary varieties. The window and the algebraic
volume comparison are obtained on this model, without a dimension input. -/
theorem BalancedPower.big_of_boundary_strata (ha : BalancedPower h W d A) (hd : 0 < d)
    (ht : ∀ K : Set W.T.X, IsClosed K → IsIrreducible K → K ⊆ W.edge → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap A)) : Big A := by
  obtain ⟨φ,hi,hs⟩ := ha.interior h W
  have hc := (fixedCollars_iff_strata W.snc.isClosed W.snc.isCartier hi hs).mpr ht
  obtain ⟨s,hp⟩ := exists_pure W.T.π
  have hp' : PureDim W.T.ratPt s := fun x ↦ hp _ ▸ W.T.π.hasDim_an x
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := W.T.π)
  obtain ⟨κ,_⟩ := FS.reference (ι := ι)
  exact big_of_window W.T (ha.windowApprox h W hd hp' (kform W.T cxPt i κ) hc)

/-- No estimate in other degrees is needed. At the common degree `d*n`,
`A^n` is adapted and `B^d` has the upper bound. Hence `A^n / B^d` is
effective, with no boundary loss. In particular the one-sided big model
is not substituted for the chosen balanced model. -/
theorem BalancedPower.big_iff_upperBig (ha : BalancedPower h W d A) (hd : 0 < d) :
    Big A ↔ Restriction.UpperBig h W := by
  refine ⟨fun hb ↦ Restriction.upper_of_big h W ⟨d,A,hd,ha.basePower h W,hb⟩,?_⟩
  rintro ⟨n,B,hn,hB,hbig⟩
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  obtain ⟨g,hg⟩ := Restriction.UpperPower.pow h W hB hd
  rw [Nat.mul_comm n d] at hg
  obtain ⟨f,hf⟩ := ha.powers h W n
  have he := Presents.eff (w := baseWeight h W ^ (d*n)) W.snc
    (fun y ↦ pow_pos (baseWeight_pos h W y) _) p hg hf
  have hh := (hbig.pow hd).mul_eff he
  rw [mul_comm,div_mul_cancel] at hh
  exact hh.of_pow hn

theorem BalancedPower.big_iff_baseBig (ha : BalancedPower h W d A) (hd : 0 < d) :
    Big A ↔ BaseBig h W :=
  ⟨fun hb ↦ ⟨d,A,hd,ha.basePower h W,hb⟩,
    fun hb ↦ (ha.big_iff_upperBig h W hd).mpr (Restriction.upper_of_big h W hb)⟩

open private balancedAt_mul balanced_of_frames from DengVolumeBridge

/-- The reciprocal is subpower as well, unlike for an arbitrary adapted
model. Thus the same model can be pulled back in every multiple. -/
theorem BalancedPower.balanced_pow (ha : BalancedPower h W d A) (n : ℕ) :
    BalancedPower h W (d*n) (A^n) := by
  apply balanced_of_frames h W (ha.powers h W n)
  intro y _
  apply balancedAt_mul h W (d := d) _ n
  obtain ⟨g,hg⟩ := ha
  obtain ⟨U,u,v,ho,hy,_,hv,ht⟩ := hg y
  exact ⟨U,v,ho,hy,fun p hp ↦ (hv p hp).1,ht⟩

open private radius_zero from DengBasePositive

private theorem upper_of_pos_limit {U : Set W.T.ratPt} {q : Off W.edge → ℝ}
    (ht : ∀ y ∈ U, ∃ c : ℝ, 0 < c ∧ Tendsto q (punct W.edge y) (𝓝 c)) :
    Upper W.edge U q := by
  intro y hy hd a ε hε
  obtain ⟨c,hc,hl⟩ := ht y hy
  refine ⟨c+1,by positivity,?_⟩
  filter_upwards [hl.eventually_lt_const (lt_add_one c),
    (radius_zero W.snc.isClosed hd a).eventually_lt_const zero_lt_one,
    (punct_val _ _).eventually (a.pos W.snc.isClosed)] with p hp hr hp'
  have h1 := Real.rpow_le_rpow_of_exponent_ge hp' hr.le (neg_nonpos.mpr hε.le)
  rw [Real.rpow_zero] at h1
  exact hp.le.trans (le_mul_of_one_le_right (by positivity) h1)

/-- Strengthen the fractional reciprocal bound of `SmoothMarked.basePower`:
positive continuous limits give both subpower estimates in the original
frames, not just a new adapted model in degree `d`. -/
theorem SmoothMarked.balanced {η : Form W.T.ratPt} (hs : SmoothMarked h W d A η) :
    BalancedPower h W d A := by
  obtain ⟨g,φ,hg,hm,hw⟩ := hs
  refine ⟨g,fun x ↦ ?_⟩
  obtain ⟨V,u,v,ho,hx,hu,hv,-⟩ := hg x
  let l := MetricCocycle.length (baseWeight h W ^ d) v
  have hl (y : W.T.ratPt) (hy : y ∈ V) : ∃ c : ℝ, 0 < c ∧ Tendsto l (punct W.edge y) (𝓝 c) := by
    obtain ⟨U,ξ,hy',_,he,_⟩ := hm y _ ⟨u,hu y hy,rfl⟩
    have ht := (Complex.continuous_re.continuousAt.comp
      (ξ.smoothOn_value hy').continuousAt).tendsto.neg.comp (punct_nhds W.edge y)
    have ht' : Tendsto (fun p ↦ Real.log (l p ^ 2)) (punct W.edge y) (𝓝 (-(ξ.value y).re)) := by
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
    refine ⟨_,Real.sqrt_pos.mpr (Real.exp_pos _),ht'.rexp.sqrt.congr ?_⟩
    intro p
    have hp : 0 < l p := mul_pos (norm_pos_iff.mpr (vals_ne v p)) (pow_pos (baseWeight_pos h W p) d)
    rw [Real.exp_log (pow_pos hp 2),Real.sqrt_sq hp.le]
  refine ⟨V,u,v,ho,hx,hu,hv,upper_of_pos_limit W hl,upper_of_pos_limit W ?_⟩
  intro y hy
  obtain ⟨c,hc,ht⟩ := hl y hy
  exact ⟨c⁻¹,inv_pos.mpr hc,ht.inv₀ hc.ne'⟩

end SelectedFrame.GriffithsPatch

open Bridge434.Jac OAI.NumberTheory.EffectiveVojta
namespace SelectedFrame.SectionModel
open Higgs Restriction GriffithsPatch
variable {l : ℕ} (X : F.SectionModel (l+1)) (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "D₁" => X.T.B.boundary.divisor
local notation "μ₁" => X.T.B.μ
local notation "E₁" => X.T.B.μ.hom ⁻¹' X.W.edge

variable {e : ℕ} {a : Cn e ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}

/-- Unipotent normal monodromy on a curve: one big degree-one base
model, any selected boundary, and all even powers including degree zero.
Only the strictly positive powers are asserted to be big. -/
theorem gradeReading_unipotent_curve (hu : X.r.UnipotentBaseBoxes h a X.W)
    (hd : topologicalKrullDim P.O.X = 1) :
    ∃ A : X.W.T.X.Line, Big A ∧ BalancedPower h X.W 1 A ∧ ∀ k : ℕ,
      X.r.GradeWeightFrames h X.W X.T.B (2*k) (((μ₁).hom.lineMap A) ^ (2*k)) ∧
      (0 < k → Big (((μ₁).hom.lineMap A) ^ (2*k))) := by
  obtain ⟨A,hbig,hbal,hall⟩ := X.positive_unipotent_curve_frames h hu hd
  refine ⟨A,hbig,hbal,fun k ↦ ?_⟩
  obtain ⟨hm,hp,hl⟩ := hall k
  obtain ⟨g,hg,hr⟩ := X.r.gradeReading_prolongs h X.T.B (2*k) hp
  exact ⟨⟨hm,hp,hl,g,hg,(X.r.gradeMarking_iff_adapted h X.W X.T.B hm g).mp hr,hr⟩,
    fun hk ↦ (X.T.B.big_pull_of_big hbig).pow (Nat.mul_pos (by decide) hk)⟩

/-- The base exponent is `d`; the pulled-back line has exponent `k`,
not `d*k`. We keep the full marking even in odd degree. It is only the
identification with the untwisted positive line that requires evenness. -/
structure GradePullback (d : ℕ) (A : X.W.T.X.Line) : Prop where
  pos : 0 < d
  balanced : BalancedPower h X.W d A
  marked : ∀ k : ℕ, X.r.MarkedTop h X.W X.T.B (d*k) (((μ₁).hom.lineMap A)^k)
  even : ∀ k : ℕ, Even (d*k) →
    X.r.GradeWeightFrames h X.W X.T.B (d*k) (((μ₁).hom.lineMap A)^k)

variable {d : ℕ} {A : X.W.T.X.Line}

/-- The source using rational local estimates. There is no bigness
premise, and the two alternatives concerning the selected boundary are
retained. In particular an even clearing degree works for *all* `k`. -/
theorem gradeReading_pullback (hg : RationalBaseEstimate h X.W)
    (hd : IsClosed (E₁ \ D₁) ∨ X.r.griffithsLogGauge h X.T.B) :
    ∃ (d : ℕ) (A : X.W.T.X.Line), X.GradePullback h d A := by
  obtain ⟨d,A,hpos,ha,hall⟩ := X.griffiths_pullback_frames h hg hd
  exact ⟨d,A,hpos,ha,fun k ↦ (hall k).1,
    fun k ↦ X.r.gradeReading_of_markedTop h X.W X.T.B (hall k).1⟩

/-- A single specified balanced power suffices. No rational estimates or
other degrees downstairs need to be supplied. -/
theorem gradeReading_of_balanced (ha : BalancedPower h X.W d A) (hp : 0 < d)
    (hd : IsClosed (E₁ \ D₁) ∨ X.r.griffithsLogGauge h X.T.B) :
    X.GradePullback h d A := by
  have hm (k : ℕ) : X.r.MarkedTop h X.W X.T.B (d*k) (((μ₁).hom.lineMap A)^k) := by
    have ht := X.markedTop_of_balanced h (ha.balanced_pow h X.W k) hd
    rwa [map_pow] at ht
  exact ⟨hp,ha,hm,fun k ↦ X.r.gradeReading_of_markedTop h X.W X.T.B (hm k)⟩

/-- An explicit uniform subfamily, even when the clearing degree is odd. -/
theorem GradePullback.twice (H : X.GradePullback h d A) (k : ℕ) :
    X.r.GradeWeightFrames h X.W X.T.B (2*(d*k)) (((μ₁).hom.lineMap A)^(2*k)) := by
  rw [mul_left_comm 2 d k]
  exact H.even (2*k) (even_iff_exists_two_mul.mpr ⟨d*k,mul_left_comm d 2 k⟩)

/-- A smooth marked metric in just one positive degree supplies the big
line in all dimensions. There is no independent positivity, estimate in
other degrees, or algebraization hypothesis upstairs. -/
theorem gradeReading_of_smooth {η : Form X.W.T.ratPt} (hs : SmoothMarked h X.W d A η)
    (hp : 0 < d) (hd : IsClosed (E₁ \ D₁) ∨ X.r.griffithsLogGauge h X.T.B) :
    X.GradePullback h d A ∧ Big A ∧ ∀ k : ℕ, 0 < k → Big (((μ₁).hom.lineMap A)^k) := by
  have hb := hs.big h X.W hp
  exact ⟨X.gradeReading_of_balanced h (hs.balanced h X.W) hp hd,hb,
    fun _ hk ↦ (X.T.B.big_pull_of_big hb).pow hk⟩

/-- In arbitrary dimension the unipotent boxes remove the clearing
degree, but do not by themselves supply bigness or separate the boundary. -/
theorem gradeReading_unipotent_pullback (hu : X.r.UnipotentBaseBoxes h a X.W)
    (hd : IsClosed (E₁ \ D₁) ∨ X.r.griffithsLogGauge h X.T.B) :
    ∃ A : X.W.T.X.Line, X.GradePullback h 1 A := by
  obtain ⟨U,hU,-⟩ := baseFamily h X.W
    ((X.r.rationalBaseEstimate_of_unipotentAxes h a X.W hu).estimate h X.W)
  exact ⟨U 1,X.gradeReading_of_balanced h
    (X.r.balanced_of_unipotentAxes h a X.W hu (hU 1)) one_pos hd⟩

/-- For a geometric test on the selected model, recover the bigness of
precisely the lines in `GradePullback.even`, and of odd powers as well. -/
theorem GradePullback.big_of_strata (H : X.GradePullback h d A)
    (ht : ∀ K : Set X.W.T.X, IsClosed K → IsIrreducible K → K ⊆ X.W.edge → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap A)) :
    Big A ∧ ∀ k : ℕ, 0 < k → Big (((μ₁).hom.lineMap A)^k) := by
  have hb := H.balanced.big_of_boundary_strata h X.W H.pos ht
  exact ⟨hb,fun _ hk ↦ (X.T.B.big_pull_of_big hb).pow hk⟩

open private big_base_curve from DengTopMetricFrame

/-- The rational (not necessarily unipotent) curve case still needs a
clearing degree. There is no extra upstairs assumption or bigness test. -/
theorem gradeReading_curve (hg : RationalBaseEstimate h X.W)
    (hd : topologicalKrullDim P.O.X = 1) :
    ∃ (d : ℕ) (A : X.W.T.X.Line), X.GradePullback h d A ∧ Big A ∧
      ∀ k : ℕ, 0 < k → Big (((μ₁).hom.lineMap A)^k) := by
  obtain ⟨d,A,hpos,ha,hall⟩ := X.griffiths_curve_frames h hg hd
  have hb := (ha.big_iff_baseBig h X.W hpos).mpr (big_base_curve X h (hg.estimate h X.W) hd)
  exact ⟨d,A,⟨hpos,ha,fun k ↦ (hall k).1,
    fun k ↦ X.r.gradeReading_of_markedTop h X.W X.T.B (hall k).1⟩,
    hb,fun _ hk ↦ (X.T.B.big_pull_of_big hb).pow hk⟩

#print axioms Presents.adapted_of_upper_same
#print axioms Restriction.GradeMarking.stalk
#print axioms Restriction.gradeMarking_iff_adapted
#print axioms Restriction.gradeReading_of_gauge
#print axioms Restriction.gradeReading_of_markedTop
#print axioms Restriction.gradeMarking_normalized
#print axioms BalancedPower.big_iff_upperBig
#print axioms BalancedPower.balanced_pow
#print axioms SmoothMarked.balanced
#print axioms gradeReading_unipotent_curve
#print axioms gradeReading_pullback
#print axioms gradeReading_of_balanced
#print axioms GradePullback.twice
#print axioms gradeReading_of_smooth
#print axioms gradeReading_unipotent_pullback
#print axioms GradePullback.big_of_strata
#print axioms gradeReading_curve

end SelectedFrame.SectionModel
end Positive.Active
end
