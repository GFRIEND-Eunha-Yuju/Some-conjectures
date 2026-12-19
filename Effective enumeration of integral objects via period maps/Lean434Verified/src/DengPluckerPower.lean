import DengPluckerAlgebraic
import DengRoundedGauge
import DengPowerBig
import DengSheetLine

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
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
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
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)

/-! # Extension of powers of the marked Griffiths line on the sheet

The line on the open part is fixed, not an arbitrary line admitting a
metric of some given size. The logarithmic estimate below remains a
separate local input at the selected components only. -/
open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] SheetModel.smooth SheetModel.proj SheetModel.integral
local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D

def griffithsLogGauge : Prop :=
  (r.griffithsCocycle h D).HasLogGauge (fun I p => I.metric p.val)

theorem griffiths_power (hg : r.griffithsLogGauge h D) (N : ℕ) :
    ∃ M : D.Z.X.Line, (restrictLine D.boundary.divisor (D.Z.holLine cxPt M)).Isomorphic
      (r.griffithsLine h D ^ N) :=
  (r.griffithsCocycle h D).powers_of_log (fun I p => I.metric p.val) D.active_snc
    (fun I _ hi => I.metric_pos hi) (fun I K _ hi hk => I.metric_glue K hi hk) hg N

theorem griffiths_power_empty (he : ∀ x : D.Z.ratPt, x.val.support ∉ D.boundary.divisor)
    (N : ℕ) : ∃ M : D.Z.X.Line,
      (restrictLine D.boundary.divisor (D.Z.holLine cxPt M)).Isomorphic (r.griffithsLine h D ^ N) :=
  r.griffiths_power h D (fun y hy => (he y hy).elim) N

/-- The weight on the entire open complement is independent of the tensor
degree.  Bigness in just one positive degree suffices for every fixed twist,
in particular for the twist by the inverse reduced boundary line. -/
theorem griffiths_family (hg : r.griffithsLogGauge h D) :
    ∃ (w : Ω → ℝ) (N : ℕ → D.Z.X.Line), (∀ p, 0 < w p) ∧
      (∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain → I.metric p.val =
        (length w ((r.griffithsCocycle h D).frame I) p) ^ 2) ∧
      (∀ n : ℕ, Prolongs D.boundary.divisor (r.griffithsLine h D ^ n) (w ^ n) (N n)) ∧
      (∀ i j : ℕ, Eff (N (i+j) / (N i * N j))) ∧
      ((∃ d, 0 < d ∧ Big (N d)) ↔ ∀ Q : D.Z.X.Line, ∀ᶠ n in atTop, Big (N n / Q)) := by
  let C := r.griffithsCocycle h D
  obtain ⟨w,N,hw,hm,hn⟩ := C.power_family (fun I p => I.metric p.val) D.active_snc
    (fun I _ hi => I.metric_pos hi) (fun I K _ hi hk => I.metric_glue K hi hk)
    (C.rounded_gauge _ D.active_snc.isClosed hg)
  obtain ⟨p⟩ := MetricCocycle.exists_off D.active_snc
  exact ⟨w,N,hw,hm,hn,fun i j => Prolongs.power_eff D.active_snc hw p (hn i) (hn j) (hn _),
    Prolongs.big_iff D.active_snc hw hn⟩

#print axioms griffiths_family
#print axioms griffiths_power
#print axioms griffiths_power_empty
end SelectedFrame.Restriction
end Positive.Active
end
