import DengReadCertificate
import WholeMarkedEnumeration

/-! # Enumeration from analytic data on a refining sheet

Only the analytic grading and its top frames, together with the local
metric tests and a marked section, enter the refinement. Algebraization
and the match of the last arrow are not extra choices. This is a
conditional reduction; it does not strengthen the definition of a lift.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open Q478.External Bridge434.Jac OAI.NumberTheory.Vojta.Geometry
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option synthInstance.maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Whole.HypothesisCut
open Positive.Output PlaceRaw PlaceDecodeSearch PlaceCount
universe u v i
open Filter Bridge434.Cech Positive.Active Positive.PathGeneration Positive.TransportAdapter
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry.Volume Q478.Hodge Q478.Twelve.PeriodFrames
open OrderComparison Resolved PathGeneration.LocalSystem
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc FinitePatch.irr
  FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et FinitePatch.sm
  FinitePatch.qp FinitePatch.fin FinitePatch.aff FinitePatch.smT FinitePatch.affT
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open PlaceDecode PlaceInput PlaceCodes PlacePresentation PlaceNormalize PlaceSyntax PlaceDeep
open Descent AtlasComparison AtlasYoneda StackTransport
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction
attribute [local instance] finiteReal RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
  RealLocalLift.modV RealLocalLift.finV RealLocalLift.count

open Q478.Cover SelectedFrame.Restriction
attribute [local instance] SelectedFrame.Restriction.top
open scoped TensorProduct
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
open Positive.Active.SelectedFrame.SectionModel.MarkedGrading
section Patch
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K : IntermediateField ℚ ℂ} {b : Sp K ⟶ S}
  {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ}
  (P : PlaceSheet ρ L z α l)
local notation "F₀" => P.N.frameOn P.ec P.C P.Q P.hQ L.cover
private theorem analytic_compatible_on_place : PureFrameGrading.Compatible L.cover.b L.cover.Γ (F₀).A (F₀).q :=
  PureFrameTate.selected_compatible L.charts F₀
local notation "c₀" => analytic_compatible_on_place P

/-- The degree, the base extension, and the graded structure only need
work on one resolution of one refinement. We make no assertion about the
arbitrary starting depth `l`. -/
def AnalyticRefinement : Prop :=
  ∃ (W : WindowCompletion P.Q.O) (U : W.T.X.Line) (d : ℕ)
    (T : P.X.r.Twisted W U (d+1)) (j : ProjectiveEmbedding T.B.Z.π),
    T.q.map.ker ≤ P.X.T.q.map.ker ∧
      AnalyticTest (⟨P.X.r,W,U,T,j⟩ : (F₀).SectionModel (d+1)) c₀

theorem analytic_refinement_realization (h : AnalyticRefinement P) :
    ∃ (q : FiniteImage ((F₀).C.loopGroup P.X.r.b)) (X : SchFT ℂ) (τ : X ⟶ P.Q.O),
      q.map.ker ≤ P.X.T.q.map.ker ∧ Realizes P.X.r.monodromy q τ ∧ OpenTarget X := by
  obtain ⟨W,U,d,T,j,hle,hM⟩ := h
  exact ⟨T.q,T.A,T.π,hle,T.real,target_of_analytic hM⟩

theorem analytic_refinement_target (h : AnalyticRefinement P) : QuotientTarget P.X.r := by
  obtain ⟨q,X,τ,_,hr,ho⟩ := analytic_refinement_realization P h
  exact ⟨q,X,τ,hr,ho⟩

end Patch

section Nodes
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- Only action-connected K-nodes, not all complex subvarieties. -/
def ConnectedAnalytic : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → ∀ C : AtlasAction D α z, C.SaturatedConnected →
    ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ)
        (P : PlaceSheet ρ L z α l), AnalyticRefinement P

omit [NumberField K] in
theorem targets_of_connected_analytic (h : ConnectedAnalytic.{i} T b) : ConnectedTargets.{i} T b := by
  intro Z z α e hc hr hd C hC
  obtain ⟨ρ,L,l,P,hP⟩ := h Z z α e hd C hC
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  exact ⟨ρ,L,l,P,analytic_refinement_target P hP⟩

theorem condition_of_connected_analytic (h : ConnectedAnalytic.{i} T b) : CertificateCondition D b :=
  condition_of_connected_targets T b (targets_of_connected_analytic T b h)
end Nodes

/-- Geometric input on connected analytic refinements is still required.
It is not fed to the enumerating program. -/
theorem enumeration_of_analytic_for_lifts
    (step : ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (rows : List (List (𝓞 K))) (S : Finset (FinPlace K)) (h : PlaceInput.Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
      {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      {d w k : ℕ} (T : Chart D U A B d w k) (ρ : K →+* ℂ),
      letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
      RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
        ConnectedAnalytic.{i} T h.generic) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,i} g (fun _ => True) := by
  apply enumeration_of_connected_targets_for_lifts
  intro K _ rows S h D _ U A B _ _ _ _ d w k T ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro L
  exact targets_of_connected_analytic T h.generic (step K rows S h D T ρ L)

#print axioms analytic_refinement_realization
#print axioms analytic_refinement_target
#print axioms targets_of_connected_analytic
#print axioms condition_of_connected_analytic
#print axioms enumeration_of_analytic_for_lifts
end Positive.Whole.HypothesisCut
end
