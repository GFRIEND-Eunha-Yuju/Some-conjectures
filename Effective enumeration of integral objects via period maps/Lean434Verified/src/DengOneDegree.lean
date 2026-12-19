import DengGriffithsMap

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

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
open Metric LocalFrames
open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open GriffithsPatch
attribute [local instance] WindowCompletion.inc
variable (W : WindowCompletion P.O) {A : SchFT ℂ} {π : A ⟶ P.O} {m n : ℕ}
    (D : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "𝓒" => r.griffithsCocycle h D
local notation "𝓑" => baseCocycle h W
local notation "Ω" => Off D.boundary.divisor
attribute [local instance] SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 700000

/-! # A one-sided, one-degree version of the initial arrow

No information on unchosen tensor powers or inverse bound on the base
is required. In particular choosing the quotient need not wait for the
construction of a parabolic prolongation in every degree. -/
open Scheme.IdealSheafData

/-- A marked base realization with the upper estimate only. -/
def UpperPower (n : ℕ) (M' : W.T.X.Line) :=
  ∃ u, Presents W.edge ((𝓑).line ^ n) M' u
    (fun V s => Upper W.edge V (length (baseWeight h W ^ n) s))

def UpperBig : Prop := ∃ (n : ℕ) (M' : W.T.X.Line), 0 < n ∧ UpperPower h W n M' ∧ Big M'

theorem upper_of_power {M' : W.T.X.Line} (hp : BasePower h W n M') : UpperPower h W n M' := by
  obtain ⟨u,hu⟩ := hp
  exact ⟨u,hu.upper⟩

theorem upper_of_big (hp : BaseBig h W) : UpperBig h W := by
  obtain ⟨n,A,hn,ha,hb⟩ := hp
  exact ⟨n,A,hn,upper_of_power h W ha,hb⟩

/-- Multiplication is for *upper* frames only: the analogous statement for
adapted frames with these same exponents would be false. -/
theorem UpperPower.mul {i j : ℕ} {U V : W.T.X.Line}
    (hu : UpperPower h W i U) (hv : UpperPower h W j V) : UpperPower h W (i+j) (U*V) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  unfold UpperPower
  rw [pow_add,pow_add]
  exact ⟨u*v,Presents.mul_upper W.snc.isClosed (fun p => pow_pos (baseWeight_pos h W p) i)
    (fun p => pow_pos (baseWeight_pos h W p) j) hu hv⟩

theorem UpperPower.pow {i k : ℕ} {U : W.T.X.Line} (hu : UpperPower h W i U) (hk : 0 < k) :
    UpperPower h W (i*k) (U^k) := by
  induction k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k; rwa [Nat.zero_add,mul_one,pow_one]
    rw [Nat.mul_succ,pow_succ]
    exact UpperPower.mul h W (ih (Nat.pos_of_ne_zero h0)) hu

/-- The canonical anchor fixes the weight, without a growth premise. -/
def resolvedWeight (p : Ω) := Real.sqrt (((𝓒).anchor p).metric p.val)

theorem resolvedWeight_pos (p : Ω) : 0 < r.resolvedWeight h W D p :=
  Real.sqrt_pos.mpr (((𝓒).anchor p).metric_pos ((𝓒).mem_anchor p))

theorem resolvedWeight_sq (I : 𝓘) (p : Ω) (hi : p.val ∈ I.domain) :
    I.metric p.val = (length (r.resolvedWeight h W D) ((𝓒).frame I) p)^2 := by
  let C := r.griffithsCocycle h D
  have hp : 0 < (C.anchor p).metric p.val := (C.anchor p).metric_pos (C.mem_anchor p)
  have hI : p ∈ C.domain I := hi
  rw [MetricCocycle.length,mul_pow,resolvedWeight,Real.sq_sqrt hp.le,C.value_frame hI]
  exact I.metric_glue (C.anchor p) hi (C.mem_anchor p)

/-- A condition on the particular line used as the highest graded piece. -/
def MarkedTop (n : ℕ) (N : D.Z.X.Line) := Prolongs D.boundary.divisor
  (r.griffithsLine h D ^ n) (r.resolvedWeight h W D ^ n) N

theorem markedTop_of_gauge (hg : r.griffithsLogGauge h D) (n : ℕ) :
    ∃ N, r.MarkedTop h W D n N := by
  let C := r.griffithsCocycle h D
  let v := fun p => (C.anchor p).metric p.val
  have hm : ∀ (I : 𝓘) (p : Ω), p ∈ C.domain I →
      I.metric p.val = ‖vals (C.frame I).val p‖ ^ 2 * v p := by
    intro I p hi
    rw [C.value_frame hi]; exact I.metric_glue (C.anchor p) hi (C.mem_anchor p)
  exact MetricCocycle.prolong D.active_snc _ (w := r.resolvedWeight h W D ^ n)
    (fun p => pow_pos (r.resolvedWeight_pos h W D p) n)
    (C.power_frames (fun I p => I.metric p.val) n (w := v) hm
      (C.rounded_gauge _ D.active_snc.isClosed hg n))

theorem initial_of_upper {M' : W.T.X.Line} {N : D.Z.X.Line}
    (hM : UpperPower h W n M') (hN : r.MarkedTop h W D n N) :
    ∃ i : (D.μ.hom.lineMap M').toMod.Hom N.toMod, i ≠ 0 := by
  obtain ⟨u,hu⟩ := hM
  obtain ⟨v,hv⟩ := hN
  obtain ⟨g,hg⟩ := r.compare_powers h W D _ (r.resolvedWeight_pos h W D) (r.resolvedWeight_sq h W D)
  have hc := r.griffiths_regularWeight h D _ (r.resolvedWeight_pos h W D) (r.resolvedWeight_sq h W D) n
  obtain ⟨s,hs,hu'⟩ := D.marked_section (fun p => pow_pos (baseWeight_pos h W p) n)
    (fun p => pow_pos (r.resolvedWeight_pos h W D p) n) hc hu hv (hg n).1 (hg n).2
  obtain ⟨p⟩ := MetricCocycle.exists_off D.full_snc
  exact TorsionDet.eff_iff_hom.mp ⟨s,hs,p.val.val.support,(hu' p).1⟩

/-- A single positive base degree, independent of the initial quotient and
of the weight, suffices. The target is not constructed until this quotient
and its resolution are fixed. -/
theorem one_degree (hb : UpperBig h W) :
    ∃ (n : ℕ) (U : W.T.X.Line), 0 < n ∧ UpperPower h W n U ∧ Big U ∧
      ∀ (l : ℕ) (start : FiniteImage (F.C.loopGroup r.b)),
        ∃ T : r.Twisted W U l, T.q.map.ker ≤ start.map.ker ∧
          Big (T.B.twist U l) ∧ Big (T.B.twist U l / boundaryLine T.B.boundary.divisor) ∧
          (r.griffithsLogGauge h T.B → ∃ N : T.B.Z.X.Line, r.MarkedTop h W T.B n N ∧
            ∃ i : (T.B.μ.hom.lineMap U).toMod.Hom N.toMod, i ≠ 0) := by
  obtain ⟨n,U,hn,hu,hb⟩ := hb
  refine ⟨n,U,hn,hu,hb,fun l start => ?_⟩
  obtain ⟨T,hle⟩ := r.twisted W U hb l start
  refine ⟨T,hle,T.two_big.1,T.two_big.2,fun hg => ?_⟩
  obtain ⟨N,hN⟩ := r.markedTop_of_gauge h W T.B hg n
  exact ⟨N,hN,r.initial_of_upper h W T.B hu hN⟩

#print axioms upper_of_big
#print axioms UpperPower.pow
#print axioms resolvedWeight_sq
#print axioms markedTop_of_gauge
#print axioms initial_of_upper
#print axioms one_degree
end SelectedFrame.Restriction
end Positive.Active
end
