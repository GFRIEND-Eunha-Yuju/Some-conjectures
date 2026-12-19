import DengGraphGradeGrowth
import DengGraphGradeLift
import DengFilteredReadings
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
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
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
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "p₊" => index n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "Δ" => D.boundary.divisor
local notation "w" => r.positiveWeight h D
local notation "C₊" => r.positiveCocycle h D
local notation "P₊" => r.positiveLine h D
local notation "E₊" => Flat (σ₊) E₀

/-! # The determinant line in the actual zero-weight graded stalk

The storage gauge is chosen pointwise. For each flat chart separately,
the section is represented by the holomorphic lift in the tensor filtration.
The growth estimate uses the norm of the projected section, not that of
the lift. -/

def gradeReadings (U : Set D.Z.ratPt) : FilteredReadings Δ U 𝓘 (E₊)
    (EuclideanSpace ℂ ((T₊) → Fin (finrank ℂ E₀))) where
  domain I p := p.val.val ∈ I.domain
  read I p hi := PiTensorProduct.map (fun _ ↦ (((C₊).anchor p.val).change I
    (show p.val.val ∈ ((C₊).anchor p.val).domain from (C₊).mem_anchor p.val).1 hi.1).toLinearMap)
  step I p := (tensorHodgeGrading (T₊) (HodgeAdapter.grading (I.patch.flag p.val.val))).step (p₊)
  proj I p := (tensorHodgeGrading (T₊) (HodgeAdapter.grading (I.patch.flag p.val.val))).proj (p₊)
  metric p := (tensorHodgeCoords (((C₊).anchor p.val).patch.flag p.val.val) (T₊)).toLinearMap

def gradeReading (U : Set D.Z.ratPt) (s : (HolSheaf Ω).Raw) (p : OffOn Δ U) : E₊ :=
  ((C₊).anchor p.val).gradeSection n (x := p.val) ((C₊).mem_anchor p.val) s

variable {U : Set D.Z.ratPt} {y : D.Z.ratPt} {s : (HolSheaf (Off D.boundary.divisor)).Raw}
local notation "Cᵤ" => r.gradeReadings h D n U
local notation "sᵤ" => r.gradeReading h D n U

theorem gradeReading_lift (p : OffOn Δ U) (hs : ((P₊) ^ n).RegAt p.val s) :
    (Cᵤ).LiftAt ((sᵤ) s) p := by
  intro I hi
  change p.val.val ∈ I.domain at hi
  refine ⟨fun q ↦ I.gradeLift n s q.val, fun l ↦ (I.gradeLift_hol n hi hs l).comp regAt_subtype_val, ?_⟩
  filter_upwards with q hq
  change q.val.val ∈ I.domain at hq
  exact ⟨I.gradeLift_mem n (x := q.val) hq s, (I.gradeLift_proj n (x := q.val) hq s).trans
    (((C₊).anchor q.val).gradeSection_glue I n (x := q.val) ((C₊).mem_anchor q.val) hq s).symm⟩

theorem gradeReading_ne (p : OffOn Δ U) (v : (HolSheaf Ω).Rawˣ) :
    (sᵤ) v.val p ≠ 0 :=
  (((C₊).anchor p.val).gradeSection_ne_iff n (x := p.val) ((C₊).mem_anchor p.val) v.val).mpr (vals_ne v p.val)

theorem gradeReading_length (p : OffOn Δ U) (v : (HolSheaf Ω).Rawˣ) :
    ‖(Cᵤ).metric p ((sᵤ) v.val p)‖ = MetricCocycle.length ((w) ^ n) v p.val :=
  ((C₊).anchor p.val).gradeSection_length n (x := p.val) ((C₊).mem_anchor p.val) v.val

theorem gradeReading_weight {v : (HolSheaf Ω).Rawˣ} (ho : IsOpen U) (hy : y ∈ U)
    (hs : ∀ p : Ω, p.val ∈ U → ((P₊) ^ n).RegAt p v)
    (hu : Upper Δ U (MetricCocycle.length ((w) ^ n) v)) :
    (Cᵤ).Weight ((sᵤ) v.val) y := by
  constructor
  · exact Eventually.of_forall fun p ↦ r.gradeReading_lift h D n p (hs p.val p.property)
  filter_upwards [ho.eventually_mem hy] with z hz a
  simp only [gradeReading_length]
  exact (Slow.off_restrict_iff a (ho.mem_nhds hz) _).mp
    (hu.slow_all D.active_snc.isClosed (r.positive_regularWeight h D n) hs hz a)

/-- One marking works at all centres. In each compact frame it gives a
monomorphism of modules over the full analytic local ring. -/
theorem gradeReading_prolongs {N : D.Z.X.Line}
    (hp : Prolongs Δ ((P₊) ^ n) ((w) ^ n) N) :
    ∃ g : Ω → ℂ, (∀ p, g p ≠ 0) ∧ ∀ z : D.Z.ratPt,
      ∃ (U : Set D.Z.ratPt) (u : (HolSheaf D.Z.ratPt).Rawˣ) (v : (HolSheaf Ω).Rawˣ),
        IsOpen U ∧ z ∈ U ∧ (∀ y ∈ U, (D.Z.holLine cxPt N).RegAt y u) ∧
        (∀ p : Ω, p.val ∈ U → ((P₊) ^ n).RegAt p v ∧ vals v.val p = g p * vals u.val p.val) ∧
        ∀ y ∈ U, ∃ hw : (r.gradeReadings h D n U).Weight (r.gradeReading h D n U v.val) y,
          Function.Injective (FilteredReadings.line hw) := by
  obtain ⟨g,hg⟩ := hp
  refine ⟨g,hg.ne,fun z ↦ ?_⟩
  obtain ⟨U,u,v,ho,hz,hu,hv,ha⟩ := hg z
  refine ⟨U,u,v,ho,hz,hu,hv,fun y hy ↦ ?_⟩
  have hw := r.gradeReading_weight h D n (v := v) ho hy (fun p h ↦ (hv p h).1)
    (fun y hy hd a ↦ (ha y hy hd a).1)
  exact ⟨hw,FilteredReadings.line_injective hw D.active_snc ho hy
    (Eventually.of_forall fun p ↦ r.gradeReading_ne h D n p v)⟩

end SelectedFrame.Restriction
end Positive.Active
end
