import FiniteRelativeStep
import CommonSearch
import HiggsLogPullback

/-! # Enumeration using one logarithmic model for each immersed patch

The logarithmic data refer to the selected frame covering. The same partial
recursive function also handles the resolution criterion of §6. The geometric
data are used only in proving its specification.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}

/-- Allow a proper subset of the boundary. At all its points, including
crossings, the test uses the same frame cover as the one on the atlas. -/
def SelectedFrame.SingleModel (F : SelectedFrame G H L f P) : Prop :=
  ∃ (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsIntegral Y.X) (_ : IsProjective Y.π)
    (j : P.O ⟶ Y) (_ : IsOpenImmersion j.hom) (D : Set Y.X),
    DenseRange j.hom ∧ NC Y.π D ∧ D ⊆ (Set.range j.hom)ᶜ ∧
    LogPullback.DiscTest F.B F.C.covering F.C.laws j D ∧ Big (logCanonical Y.π D)

theorem SelectedFrame.SingleModel.sections {F : SelectedFrame G H L f P}
    (h : F.SingleModel) : RankSections F.B F.C.covering F.C.laws := by
  obtain ⟨Y,hsm,hi,hp,j,ho,D,hd,hD,off,test,big⟩ := h
  exact RankSections.of_big_log_model hd hD off test big

namespace PolarizedCover
open FlagIsometry
attribute [local instance] addW modW normV modV finV count flagAction
variable {J : ComplexAtlas D} (P : PolarizedCover J)

/-- There are no universal quantifiers over compactifications, covers of the
window, frames, or resolutions in this criterion. -/
def SingleModelEstimate : Prop :=
  letI := finiteDimensional_real P.b
  ∀ I : ImmersedPatch J, ∃ F : SelectedFrame P.Γ P.W (J.liftReduced P.selected) I.f I.patch,
    F.SingleModel

theorem finiteEstimate_of_singleModel (h : P.SingleModelEstimate) : P.FiniteEstimate := by
  let := finiteDimensional_real P.b
  intro I
  obtain ⟨F,hF⟩ := h I
  exact ⟨F,hF.sections⟩
end PolarizedCover

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
  {d w k : ℕ} (T : ZeroJoin.Chart D A B C d w k) (σ : Sp ℂ ⟶ S)

theorem normalStep_of_single_model [S.IsSeparated] [GroupoidLaws D]
    (lifts : letI := ChartFiniteType.pullback_sft T σ
             ∃ P : PolarizedCover (RelativeDiagonal.J₀ D σ), P.SingleModelEstimate) :
    PlaceFiber.NormalStepAt D σ := by
  let := ChartFiniteType.pullback_sft T σ
  obtain ⟨P,est⟩ := lifts
  exact normalStep_of_finite_estimate T σ ⟨P,P.finiteEstimate_of_singleModel est⟩

#print axioms SelectedFrame.SingleModel.sections
#print axioms PolarizedCover.finiteEstimate_of_singleModel
#print axioms normalStep_of_single_model
end Positive.Active

open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output.PlaceRaw
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation PlaceCodes Active

/-- Restrict the correctness domain without changing the program. -/
theorem Covers.mono {f : Input →. List Word}
    {p q : ∀ {D : Atlas (Sp ℂ)}, ComplexAtlas D → Prop} (h : Covers.{u,v} f p)
    (le : ∀ {D : Atlas (Sp ℂ)} (J : ComplexAtlas D), q J → p J) : Covers.{u,v} f q := by
  intro c K _ rows d w k r v p' q' E unitCode invCode rep S hS D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  let := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ hS.generic)
  intro route
  exact h c K rows d w k r v p' q' E unitCode invCode rep S hS D F t U A B T hv H hq hE
    (le _ route)

theorem partrec_finite :
    ∃ f : Input →. List Word, Partrec f ∧ Covers.{u,v} f (fun J =>
      (∃ L : RealLocalLift.{i} J, L.cover.FiniteEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := partrec_enumerate.{u,v}
  refine ⟨f,hf,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  let := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
  intro route
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress : PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic) := by
    rcases route with ⟨L,est⟩ | resolved
    · exact normalStep_of_finite_estimate T _ ⟨L.cover,est⟩
    · exact TheoremSix.normal_step T _ openQuotients resolved
  exact ok c _ (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE progress)

theorem partrec_single_model :
    ∃ f : Input →. List Word, Partrec f ∧ Covers.{u,v} f (fun J =>
      (∃ L : RealLocalLift.{i} J, L.cover.SingleModelEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := partrec_finite.{u,v,i}
  refine ⟨f,hf,ok.mono ?_⟩
  rintro D J (⟨L,hL⟩ | resolved)
  · exact .inl ⟨L,L.cover.finiteEstimate_of_singleModel hL⟩
  · exact .inr resolved

#print axioms Covers.mono
#print axioms partrec_finite
#print axioms partrec_single_model
end Positive.Output.PlaceRaw
end
