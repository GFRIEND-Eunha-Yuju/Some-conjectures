import HiggsPluckerFrame
import DengTwist
import DengRoundedGauge
import DengPowerBig

/-! # The Griffiths line before selecting a finite quotient

The compactification `W` and the determinant metric depend only on the
original window and its polarized frame. Neither the weight of a tensor
power nor a deep cover is used to define the line or its metric.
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

namespace WindowCompletion
variable {O : SchFT ℂ} (W : WindowCompletion O)

abbrev edge := (Set.range W.j.hom)ᶜ

/-- The inverse on precisely the complement of the compactification boundary. -/
def inside (p : Off W.edge) : O.ratPt :=
  ((W.j.mem_range_analytic_pt p.val).mpr (not_not.mp p.property)).choose

theorem inside_eq (p : Off W.edge) : W.j.pt (W.inside p) = p.val :=
  ((W.j.mem_range_analytic_pt p.val).mpr (not_not.mp p.property)).choose_spec

theorem hol_inside (p : Off W.edge) : HolAt W.inside p := by
  obtain ⟨d,hd,ed⟩ := W.j.exists_regAt_lift
    (show HolAt (fun p : Off W.edge => p.val) p from regAt_subtype_val)
    ⟨W.inside p,W.inside_eq p⟩
  apply hd.congr
  filter_upwards [ed] with q hq
  exact (W.j.isOpenEmbedding_pt _).injective (hq.trans (W.inside_eq q).symm)

theorem continuous_inside : Continuous W.inside := continuous_iff_continuousAt.mpr
  fun p => (W.hol_inside p).continuousAt

def embed (x : O.ratPt) : Off W.edge := ⟨W.j.pt x, not_not.mpr
  ((W.j.mem_range_analytic_pt _).mp ⟨x,rfl⟩)⟩

@[simp] theorem inside_embed (x : O.ratPt) : W.inside (W.embed x) = x :=
  (W.j.isOpenEmbedding_pt _).injective (W.inside_eq (W.embed x))

@[simp] theorem embed_inside (p : Off W.edge) : W.embed (W.inside p) = p :=
  Subtype.ext (W.inside_eq p)
end WindowCompletion

/-- The identity refinement loses no points of the original quotient. -/
def FinitePatch.wholeRefinement {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
    (P : FinitePatch J) : P.Shrink :=
  ⟨P,𝟙 _,𝟙 _,denseRange_id,denseRange_id,IsPullback.id_horiz P.g.hom,(Category.id_comp _).symm⟩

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
local notation "Ω" => Off W.edge
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement

open scoped Classical in
def baseFactor (I K : 𝓘) (p : Ω) : ℂ :=
  if e : W.inside p ∈ I.domain h ∧ W.inside p ∈ K.domain h then
    I.factor K h e.1 e.2 rfl else 0

theorem baseFactor_eq (I K : 𝓘) {p : Ω}
    (hi : W.inside p ∈ I.domain h) (hk : W.inside p ∈ K.domain h) :
    baseFactor h W I K p = I.factor K h hi hk rfl := dite_eq_left ⟨hi,hk⟩

theorem hol_baseFactor (I K : 𝓘) (p : Ω) (hi : W.inside p ∈ I.domain h)
    (hk : W.inside p ∈ K.domain h) : HolAt (baseFactor h W I K) p := by
  apply I.hol_factor_along K h (a := W.inside) (a' := W.inside)
    (((I.isOpen_domain h).inter (K.isOpen_domain h)).preimage W.continuous_inside)
    (show W.inside p ∈ I.domain h ∩ K.domain h from ⟨hi,hk⟩)
    W.continuous_inside.continuousOn W.continuous_inside.continuousOn (W.hol_inside p)
    (fun _ e => e.1) (fun _ e => e.2) (fun _ _ => rfl)
  exact fun _ e => baseFactor_eq h W I K e.1 e.2

/-- A genuine analytic cocycle on the *base*, not just on a selected sheet. -/
def baseCocycle : HolCocycle Ω 𝓘 where
  domain I := W.inside ⁻¹' I.domain h
  opened I := (I.isOpen_domain h).preimage W.continuous_inside
  cover p := by
    obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h (W.inside p)
    exact ⟨I,hi⟩
  factor := baseFactor h W
  hol := hol_baseFactor h W
  ne I K p hi hk := by
    rw [baseFactor_eq h W I K hi hk]; exact I.factor_ne K h hi hk rfl
  cocycle I K T p hi hk ht := by
    rw [baseFactor_eq h W I K hi hk,baseFactor_eq h W K T hk ht,baseFactor_eq h W I T hi ht]
    exact I.factor_comp K T h hi hk ht rfl rfl

def baseMetric (I : 𝓘) (p : Ω) : ℝ := I.metric h (W.inside p)

theorem baseMetric_glue (I K : 𝓘) (p : Ω) (hi : p ∈ (baseCocycle h W).domain I)
    (hk : p ∈ (baseCocycle h W).domain K) : baseMetric h W I p =
      ‖(baseCocycle h W).factor I K p‖ ^ 2 * baseMetric h W K p := by
  change _ = ‖baseFactor h W I K p‖ ^ 2 * _
  rw [baseFactor_eq h W I K hi hk]; exact I.metric_glue K h hi hk rfl

/-- Length, with the actual chart chosen at each point fixed once and for all. -/
def baseWeight (p : Ω) := Real.sqrt (baseMetric h W ((baseCocycle h W).anchor p) p)

theorem baseWeight_pos (p : Ω) : 0 < baseWeight h W p :=
  Real.sqrt_pos.mpr (((baseCocycle h W).anchor p).metric_pos h ((baseCocycle h W).mem_anchor p))

theorem baseWeight_sq (I : 𝓘) (p : Ω) (hi : p ∈ (baseCocycle h W).domain I) :
    baseMetric h W I p = (length (baseWeight h W) ((baseCocycle h W).frame I) p) ^ 2 := by
  let C := baseCocycle h W
  have hp : 0 < baseMetric h W (C.anchor p) p := (C.anchor p).metric_pos h (C.mem_anchor p)
  rw [MetricCocycle.length,mul_pow,baseWeight,Real.sq_sqrt hp.le,C.value_frame hi]
  exact baseMetric_glue h W _ _ _ hi (C.mem_anchor p)

def BaseEstimate := (baseCocycle h W).HasLogGauge (baseMetric h W)

def BasePower (n : ℕ) (A : W.T.X.Line) :=
  Prolongs W.edge ((baseCocycle h W).line ^ n) (baseWeight h W ^ n) A

theorem BasePower.unique {n : ℕ} {A B : W.T.X.Line}
    (ha : BasePower h W n A) (hb : BasePower h W n B) : A.Isomorphic B :=
  Prolongs.unique W.snc (fun p => pow_pos (baseWeight_pos h W p) _) ha hb

/-- A single estimate on the base determines all tensor degrees, including
ones chosen later as a function of the desired weight. -/
theorem baseFamily (hg : BaseEstimate h W) :
    ∃ N : ℕ → W.T.X.Line, (∀ n, BasePower h W n (N n)) ∧
      (∀ i j, Eff (N (i+j) / (N i * N j))) ∧
      ((∃ d, 0 < d ∧ Big (N d)) ↔ ∀ Q : W.T.X.Line, ∀ᶠ n in atTop, Big (N n / Q)) := by
  let C := baseCocycle h W
  let v := fun p => baseMetric h W (C.anchor p) p
  have hv (p) : 0 < v p := (C.anchor p).metric_pos h (C.mem_anchor p)
  have hm : ∀ i p, p ∈ C.domain i → baseMetric h W i p = ‖vals (C.frame i).val p‖ ^ 2 * v p := by
    intro i p hi
    rw [C.value_frame hi]; exact baseMetric_glue h W _ _ _ hi (C.mem_anchor p)
  choose N hN using fun n => MetricCocycle.prolong W.snc _ (w := baseWeight h W ^ n)
    (fun p => pow_pos (baseWeight_pos h W p) n)
    (C.power_frames (baseMetric h W) n (w := v) hm (C.rounded_gauge _ W.snc.isClosed hg n))
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  exact ⟨N,hN,fun i j => Prolongs.power_eff W.snc (baseWeight_pos h W) p (hN i) (hN j) (hN _),
    Prolongs.big_iff W.snc (baseWeight_pos h W) hN⟩

#print axioms baseCocycle
#print axioms baseMetric_glue
#print axioms baseWeight_sq
#print axioms BasePower.unique
#print axioms baseFamily
end SelectedFrame.GriffithsPatch
end Positive.Active
end
