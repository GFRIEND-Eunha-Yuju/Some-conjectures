import DengTwist
import RegularSearch

/-! # From one twisted sheet to effective enumeration

Only the comparison on the selected sheet is required. A big logarithmic
line with the disc test on a completion implies this one-sheet condition,
via a choice of the exponent before reduction of the monodromy group.
-/
noncomputable section
open Set Filter Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
open TransverseOrders BoundaryDetection
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}

namespace SelectedFrame
variable {F : SelectedFrame G H L f P}

/-- The residual geometric test refers to a single sheet, line and exponent.
The model on which the estimate holds can be chosen with the exponent. -/
def DeepComparison (F : SelectedFrame G H L f P) : Prop :=
  ∃ (r : F.Restriction) (W : WindowCompletion P.O) (D : W.T.X.Line) (l : ℕ)
    (T : r.Twisted W D l) (k : ℕ), 0 < k ∧ k ≤ l + 1 ∧ T.B.Comparison D k

theorem DeepComparison.sheet (h : F.DeepComparison) : ∃ r : F.Restriction, r.HasSheet := by
  obtain ⟨r,_,_,_,T,_,hk,le,cmp⟩ := h
  exact ⟨r,T.sheet hk le cmp⟩

/-- The admissible data prior to the comparison exist on each immersed patch.
No assumptions about the extension of the variation enter this statement. -/
theorem twisted_data (F : SelectedFrame G H L f P) (l : ℕ) :
    ∃ (r : F.Restriction) (W : WindowCompletion P.O) (D : W.T.X.Line),
      Big D ∧ Nonempty (r.Twisted W D l) := by
  obtain ⟨r⟩ := F.has_restriction
  obtain ⟨W⟩ := P.exists_windowCompletion
  obtain ⟨D,hD⟩ := IsProjective.exists_isAmple W.T.π
  exact ⟨r,W,D,hD.big,r.exists_twisted W hD.big l⟩

/-- Start with a single big logarithmic model, possibly different from the
completion used to reduce the monodromy. -/
theorem SingleModel.deep (h : F.SingleModel) : F.DeepComparison := by
  obtain ⟨Y,hsm,hi,hp,j,ho,C,hd,hC,off,test,big⟩ := h
  obtain ⟨r⟩ := F.has_restriction
  obtain ⟨W⟩ := P.exists_windowCompletion
  obtain ⟨D,hD⟩ := IsProjective.exists_isAmple W.T.π
  obtain ⟨l,hl,all⟩ := ((eventually_gt_atTop 0).and
    (test.eventually_onModels hd hC off big W.snc.nc D)).exists
  obtain ⟨T⟩ := r.exists_twisted W hD.big l
  have := T.B.integral
  have := T.B.smooth
  have := T.B.proj
  have := T.B.rel
  have := T.B.irr
  have := T.B.fin
  have := T.B.et
  have := T.B.inc
  have := dominant_of_etale_point T.B.point
  refine ⟨r,W,D,l,T,l,hl,Nat.le_succ l,approximable_of_qEff (Eff.qEff ?_)⟩
  exact all T.B.C (T.B.v ≫ T.π) T.B.Z T.B.w T.B.μ T.B.dense
    (SFT.Hom.ext T.B.square.w.symm) T.B.square (Higgs.dim_of_etale_point _ T.B.point) T.B.boundary
end SelectedFrame

namespace PolarizedCover
open FlagIsometry
attribute [local instance] addW modW normV modV finV count flagAction
variable {J : ComplexAtlas D} (P : PolarizedCover J)

def DeepEstimate : Prop :=
  letI := finiteDimensional_real P.b
  ∀ I : ImmersedPatch J, ∃ F : SelectedFrame P.Γ P.W (J.liftReduced P.selected) I.f I.patch,
    F.DeepComparison

theorem deepEstimate_of_single (h : P.SingleModelEstimate) : P.DeepEstimate := by
  let := finiteDimensional_real P.b
  intro I
  obtain ⟨F,ok⟩ := h I
  exact ⟨F,ok.deep⟩

theorem sheetEstimate_of_deep (h : P.DeepEstimate) : P.SheetEstimate := by
  let := finiteDimensional_real P.b
  intro I
  obtain ⟨F,ok⟩ := h I
  exact ⟨F,.inl ok.sheet⟩
end PolarizedCover
#print axioms SelectedFrame.twisted_data
#print axioms SelectedFrame.SingleModel.deep
#print axioms SelectedFrame.DeepComparison.sheet
#print axioms PolarizedCover.deepEstimate_of_single
#print axioms PolarizedCover.sheetEstimate_of_deep
end Positive.Active

open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output.PlaceRaw
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation PlaceCodes Active

theorem partrec_deep :
    ∃ f : Input →. List Word, Partrec f ∧ Covers.{u,v} f (fun J =>
      (∃ L : RealLocalLift.{i} J, L.cover.DeepEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := partrec_sheet.{u,v,i}
  refine ⟨f,hf,ok.mono ?_⟩
  rintro D J (⟨L,hL⟩ | resolved)
  · exact .inl ⟨L,L.cover.sheetEstimate_of_deep hL⟩
  · exact .inr resolved

open PlaceDecode PlaceDecodeSearch

theorem partrec_deep_checked :
    ∃ g : Input →. Reply, Partrec g ∧ (∀ c, g c = Part.some none ↔ ¬ Readable c) ∧
      Covers.{u,v} (answers g) (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.DeepEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := partrec_deep.{u,v,i}
  exact ⟨checked f,partrec_checked hf,reject_iff f,covers_checked ok⟩

#print axioms partrec_deep
#print axioms partrec_deep_checked
end Positive.Output.PlaceRaw
end
