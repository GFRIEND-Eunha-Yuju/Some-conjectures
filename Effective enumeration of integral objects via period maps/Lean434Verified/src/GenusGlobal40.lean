import GenusRealModels40
import GenusBundleSpan40
import GenusArithmetic40
/-! # Global alternatives after arbitrary-spectrum boundary extension -/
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
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ

/-- Corank tests alone now suffice: the local freeness used to lift a cyclic
quotient follows from the actual real-weight tensor basis. -/
theorem models_of_corank_real (cuts : CorankCuts (h := h) (T := T) (n := n)) :
    ∀ d ≤ r.graphP₀ h n, Nonempty (Realization (ℛ d).toMod) :=
  simultaneous_models_of_corank_cuts no_occupied_defect cuts

theorem rounded_order_of_corank_real (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) (cuts : CorankCuts (h := h) (T := T) (n := n)) :
    RoundedOrder (h := h) (T := T) (n := n) :=
  (rounded_order_iff_intervals hn he hl ha).mpr
    (not_intervalDefect_of_corank_cuts (fun d _ ↦ r.degreeReadings_vb_real h W T.B n (d : ℤ)) cuts)

/-- No crossing defect, no local freeness failure. If a sheet fails, *either*
an entire interval fails algebraization and is missed by the corank cuts,
*or* there is a realized order with a genuine exterior obstruction. -/
def GlobalAlternative : Prop :=
  (IntervalDefect (h := h) (T := T) (n := n) ∧ ¬ CorankCuts (h := h) (T := T) (n := n)) ∨
  (RoundedOrder (h := h) (T := T) (n := n) ∧ ¬ TerminalSlope (h := h) (T := T) (n := n) ∧
    ExteriorDefect (h := h) (T := T) (n := n))

theorem global_alternative (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) (bad : ¬ r.HasSheet) :
    GlobalAlternative (h := h) (T := T) (n := n) := by
  have eq := rounded_order_iff_intervals (T := T) hn he hl ha
  by_cases hs : IntervalDefect (h := h) (T := T) (n := n)
  · exact .inl ⟨hs,fun cuts ↦ eq.mp (rounded_order_of_corank_real hn he hl ha cuts) hs⟩
  have ho := eq.mpr hs
  exact .inr ⟨ho,fun hπ ↦ bad (ho.of_slope hπ).2,exterior_defect_of_order ho bad⟩
end

/-- Both directions of the boundary estimate are now unconditional. All
models below are on the same refinement as the terminal slope test. -/
theorem real_deep_from_periods :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ D : W.T.X.Line,
      0 < n ∧ BasePower h W n D ∧ Big (D / boundaryLine W.edge) ∧
      ∀ l : ℕ, r.graphP₀ h n ≤ l → ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W D l, T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
        Big (T.B.twist D l) ∧ Big (T.B.twist D l / boundaryLine T.B.boundary.divisor) ∧
        (∀ k : ℤ, (r.degreeReadings h T.B n k Set.univ).toMod.VB) ∧
        (RoundedOrder (h := h) (T := T) (n := n) ↔ ¬ IntervalDefect (h := h) (T := T) (n := n)) ∧
        (CorankCuts (h := h) (T := T) (n := n) → TerminalSlope (h := h) (T := T) (n := n) →
          Big (canonical T.B.Z.π) ∧ r.HasSheet) := by
  filter_upwards [eventually_gt_atTop 0,(estimate_from_periods h W).eventual_twisted h W r] with n hn hs
  intro he
  obtain ⟨D,hD,hb,ht⟩ := hs
  refine ⟨D,hn,hD,hb,fun l hl start ↦ ?_⟩
  obtain ⟨T,hT,hk⟩ := ht l start
  have ha := upper_of_power h W hD
  exact ⟨T,hT,hk,T.two_big.1,T.two_big.2,r.degreeReadings_vb_real h W T.B n,
    rounded_order_iff_intervals hn he hl ha,fun cuts ↦ (rounded_order_of_corank_real hn he hl ha cuts).of_slope⟩

/-- One downstairs choice per exponent suffices for all initial quotients
and all depths above the actual last possible order. The disjunction holds
on *every* such refinement, not just on some arbitrarily chosen witness. -/
def GlobalTail : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → ∃ D : W.T.X.Line,
    0 < n ∧ BasePower h W n D ∧ Big (D / boundaryLine W.edge) ∧
    ∀ l : ℕ, r.graphP₀ h n ≤ l →
      (∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W D l, T.s = 1 ∧ T.q.map.ker ≤ start.map.ker) ∧
      ∀ T : r.Twisted W D l, Big (T.B.twist D l) ∧
        Big (T.B.twist D l / boundaryLine T.B.boundary.divisor) ∧
        ¬ Big (canonical T.B.Z.π) ∧ GlobalAlternative (h := h) (T := T) (n := n)

theorem global_tail (bad : ¬ r.HasSheet) : r.GlobalTail h W := by
  filter_upwards [eventually_gt_atTop 0,(estimate_from_periods h W).eventual_twisted h W r] with n hn hs
  intro he
  obtain ⟨D,hD,hb,ht⟩ := hs
  refine ⟨D,hn,hD,hb,fun l hl ↦ ⟨ht l,fun T ↦ ?_⟩⟩
  refine ⟨T.two_big.1,T.two_big.2,?_,global_alternative hn he hl (upper_of_power h W hD) bad⟩
  exact fun hbig ↦ bad ⟨T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
    T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,hbig⟩

#print axioms global_tail
end SelectedFrame.Restriction
end Positive.Active
end

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.EffectiveVojta Q478.External Q478.Cover Q478.Cover.BoundaryInertia
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open scoped Classical ENat TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v i
namespace Positive.Whole.ConnectedCurve
open OrderComparison TransverseOrders PathGeneration.LocalSystem BoundaryDetection Resolved
open LogPullback CurvePeriod
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction finiteReal WindowCompletion.sm WindowCompletion.proj
  WindowCompletion.inc WindowCompletion.integral SheetModel.integral SheetModel.proj SheetModel.smooth
  FinitePatch.irr FinitePatch.sm RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
open Q478.Twelve.PeriodFrames Q478.Hodge SelectedFrame.Restriction
attribute [local instance] RealLocalLift.modV RealLocalLift.finV RealLocalLift.count
  SelectedFrame.Restriction.top discreteGL discreteGL_spec FinitePatch.ne FinitePatch.inc

section
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K : IntermediateField ℚ ℂ} {b : Sp K ⟶ S}
  {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ} (P : PlaceSheet ρ L z α l)
local notation "F₀" => P.N.frameOn P.ec P.C P.Q P.hQ L.cover

def AllGlobalTails : Prop :=
  ∀ W : WindowCompletion P.Q.O,
    P.X.r.GlobalTail (PureFrameTate.selected_compatible L.charts F₀) W

theorem all_global_tails_of_no_quotient (bad : ¬ QuotientTarget P.X.r) : AllGlobalTails P :=
  fun W ↦ P.X.r.global_tail (PureFrameTate.selected_compatible L.charts F₀) W
    (fun hs ↦ bad (quotient_of_sheet hs))
end

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

include T in
/-- The node and modification are fixed before the complex embedding, lifting,
level, sheet, completion, exponent, downstairs line and depth are varied. -/
theorem global_arithmetic_obstruction (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (hn : ¬ CertificateCondition D b) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z)
      (_ : LocallyOfFiniteType z) (C : AtlasAction D α z) (M : NormalModification C), C.SaturatedConnected ∧
      NodeSaturated D α z ∧ 1 < topologicalKrullDim Z ∧ M.O = z.smoothLocus ∧ ¬ M.Complex ∧
      ∀ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
        1 < topologicalKrullDim (pullback z (Sp.map σ) : Scheme.{0}) ∧
        (∀ x, ¬ Detected (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)) (fibreMap e σ x)) ∧
        ¬ LocalTarget (C.baseChange (IsPullback.of_hasPullback z (Sp.map σ))) ∧
        ∀ (L' : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ),
          Nonempty (PlaceSheet σ L' z α l) ∧ ∀ P : PlaceSheet σ L' z α l,
            1 < topologicalKrullDim P.Q.O.X ∧ ¬ QuotientTarget P.X.r ∧
              ¬ OpenTarget P.Q.O ∧ ¬ OpenTarget P.X.T.B.Z ∧ AllGlobalTails P := by
  obtain ⟨Z,z,α,e,hc,hr,ht,C,M,hC,hs,hd,hm,bad,hσ⟩ := higher_obstruction T b ρ L hn
  refine ⟨Z,z,α,e,hc,hr,ht,C,M,hC,hs,hd,hm,bad,?_⟩
  intro σ
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  obtain ⟨hbase,hx,hl,hp⟩ := hσ σ
  refine ⟨hbase,hx,hl,fun L' l ↦ ⟨(hp L' l).1,fun P ↦ ?_⟩⟩
  obtain ⟨hdim,hq,hopen,hmodel⟩ := (hp L' l).2 P
  exact ⟨hdim,hq,hopen,hmodel,all_global_tails_of_no_quotient P hq⟩

#print axioms all_global_tails_of_no_quotient
#print axioms global_arithmetic_obstruction
end Positive.Whole.ConnectedCurve
end
