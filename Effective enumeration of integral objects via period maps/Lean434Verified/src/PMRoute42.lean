import PMEndpoint42
import GenusProposition40
import GenusGlobal40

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
open Deng.SatSingular OAI.NumberTheory.Vojta.Geometry.Numerical

/-- A separating functional for a genuine image on a refinement at exactly
its marked length. In particular a fake choice of a graded model, a different
power or an unrelated cover is not allowed. -/
def SeparatedEndpoints (start : FiniteImage (F.C.loopGroup r.b)) : Prop :=
  ∀ cutoff : ℕ, ∃ (n : ℕ) (D : W.T.X.Line), cutoff ≤ n ∧ 0 < n ∧ Even n ∧
    BasePower h W n D ∧ Big (D / boundaryLine W.edge) ∧
    ∃ T : r.Twisted W D (r.graphP₀ h n), T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
      ∃ a U S, AtOrder (h := h) (T := T) (n := n) a U S ∧ 0 < a ∧ Eff (S / U) ∧
        let Q := T.B.twist D (r.graphP₀ h n)
        ∃ Φ : NOne T.B.Z.X →ₗ[ℝ] ℝ, Φ (numClass Q) = 1 ∧
          (∀ z ∈ pseudoeffective T.B.Z.X, 0 ≤ Φ z) ∧
          (∀ M : T.B.Z.X.Line, Approximable M → 0 ≤ Φ (numClass M)) ∧
          (a : ℝ) ≤ Φ (numClass U) ∧ Φ (numClass U) ≤ Φ (numClass S) ∧
          ∀ b d : ℕ, b < a * d → Φ (numClass (Q ^ b / S ^ d)) ≤ -1

theorem separated_of_no_sheet (start : FiniteImage (F.C.loopGroup r.b)) (bad : ¬ r.HasSheet) :
    r.SeparatedEndpoints h W start := by
  intro cutoff
  obtain ⟨n,D,hc,hn,he,hd,hb,T,hs,hk,a,U,S,ho⟩ := r.endpoint_at_length h W start cutoff
  obtain ⟨ha,hef,hpos⟩ := ho.geometry
  have hbad : ¬ Big (T.B.twist D (r.graphP₀ h n) ^ a / U) := fun x ↦ bad (hpos x).2
  obtain ⟨Φ,hΦ,hp,hA,hu,hS⟩ := residual_separator (Z := T.B.Z) T.two_big.1 hbad
  exact ⟨n,D,hc,hn,he,hd,hb,T,hs,hk,a,U,S,ho,ha,hef,Φ,hΦ,hp,hA,hu,hS S hef⟩

/-- A single image with big residual suffices. No test on unrelated arrows. -/
def PositiveEndpoint : Prop :=
  ∃ (n : ℕ) (D : W.T.X.Line) (T : r.Twisted W D (r.graphP₀ h n)) (a : ℕ) (U S : T.B.Z.X.Line),
    AtOrder (h := h) (T := T) (n := n) a U S ∧ Big (T.B.twist D (r.graphP₀ h n) ^ a / U)

theorem PositiveEndpoint.sheet {r : F.Restriction} {h : PureFrameGrading.Compatible b G F.A F.q}
    {W : WindowCompletion P.O} (ok : r.PositiveEndpoint h W) : r.HasSheet := by
  obtain ⟨n,D,T,a,U,S,ho,hb⟩ := ok
  exact (ho.geometry.2.2 hb).2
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
local notation "c₀" => PureFrameTate.selected_compatible L.charts F₀

def PlacePositive : Prop := P.X.r.PositiveEndpoint c₀ P.X.W

def PlaceSeparated : Prop := P.X.r.SeparatedEndpoints c₀ P.X.W P.X.T.q

theorem place_failure (bad : ¬ QuotientTarget P.X.r) : PlaceSeparated P :=
  P.X.r.separated_of_no_sheet c₀ P.X.W P.X.T.q (fun hs ↦ bad (quotient_of_sheet hs))

theorem quotient_of_place_positive (ok : PlacePositive P) : QuotientTarget P.X.r :=
  quotient_of_sheet (PositiveEndpoint.sheet ok)
end

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

section Node
variable {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U}

include T in
/-- This is the actual normalization of the arithmetic node, not merely
an open cover. The positivity premise remains to be proved in general. -/
theorem normalized_of_endpoint (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (hs : NodeSaturated D α z) {l : ℕ} (P : PlaceSheet ρ L z α l) (ok : PlacePositive P) :
    HasNormalizedCertificate D α z := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  apply normalized_of_window e hs
  intro haZ hftZ C M hm
  exact P.complex_of_window M hm (window_of_quotient P.N P.ec P.C P.Q P.X.r
    (quotient_of_place_positive P ok))
end Node

/-- A single action-connected higher dimensional node. This requires the
numerical obstruction for *every* complex realization and every initial
level, even though the algorithm only seeks one certificate. -/
def PersistentSeparation : Prop :=
  ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z)
      (_ : LocallyOfFiniteType z) (C : AtlasAction D α z), C.SaturatedConnected ∧
      NodeSaturated D α z ∧ 1 < topologicalKrullDim Z ∧
      ∀ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
        1 < topologicalKrullDim (pullback z (Sp.map σ) : Scheme.{0}) ∧
        (∀ x, ¬ Detected (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)) (fibreMap e σ x)) ∧
        ∀ (L' : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ),
          Nonempty (PlaceSheet σ L' z α l) ∧ ∀ P : PlaceSheet σ L' z α l,
            1 < topologicalKrullDim P.Q.O.X ∧ ¬ PlacePositive P ∧ PlaceSeparated P

theorem separation_of_failure (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (hn : ¬ CertificateCondition D b) : PersistentSeparation.{i} T b := by
  obtain ⟨Z,z,α,e,hc,hr,ht,C,M,hC,hs,hd,hm,bad,hσ⟩ := higher_obstruction T b ρ L hn
  refine ⟨Z,z,α,e,hc,hr,ht,C,hC,hs,hd,?_⟩
  intro σ
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  obtain ⟨hbase,hx,_,hp⟩ := hσ σ
  refine ⟨hbase,hx,fun L' l ↦ ⟨(hp L' l).1,fun P ↦ ?_⟩⟩
  obtain ⟨hdP,hnP,_⟩ := (hp L' l).2 P
  exact ⟨hdP,mt (quotient_of_place_positive P) hnP,place_failure P hnP⟩

/-- Neither the existence of a certificate nor the condition on the
separating functional is added to the program's inputs. The second
disjunct is a remaining mathematical obstruction, not a disproof. -/
def ArithmeticSeparation : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
    (rows : List (List (𝓞 K))) (S : Finset (FinPlace K)) (h : PlaceInput.Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) (_ : GroupoidLaws D)
    (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B) (_ : Algebra U A)
    (d w k : ℕ) (T : Chart D U A B d w k) (ρ : K →+* ℂ),
    letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
    Nonempty (RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) ∧
      PersistentSeparation.{i} T h.generic

theorem enumeration_or_separation :
    (∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,i} g (fun _ => True)) ∨
    ArithmeticSeparation.{i} := by
  by_cases hn : ArithmeticSeparation.{i}
  · exact Or.inr hn
  left
  obtain ⟨g,hg,hc,he,_⟩ := node_sheet_enumeration.{u,v,i}
  refine ⟨g,hg,hc,he,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,L,_⟩ := lift
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  apply he c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
  by_contra bad
  exact hn ⟨K,inferInstance,rows,S,h,D,inferInstance,U,A,B,inferInstance,inferInstance,
    inferInstance,inferInstance,d,w,k,T,ρ,⟨L⟩,separation_of_failure T h.generic ρ L bad⟩

#print axioms normalized_of_endpoint
#print axioms place_failure
#print axioms separation_of_failure
#print axioms enumeration_or_separation
end Positive.Whole.ConnectedCurve
end
