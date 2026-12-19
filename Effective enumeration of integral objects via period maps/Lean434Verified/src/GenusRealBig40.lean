import GenusFamily40
import GenusUniform40
import GenusPolar40

/-! # Bigness of rounded Griffiths powers with real log weights

The adapted charts have a common neighbourhood independently of the degree.
One boundary section controls the remaining fractional poles. No rationality
or extra boundary generation hypothesis is used to obtain bigness.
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
open Scheme.IdealSheafData

/-- The ordinary estimate gives a big marked power with no common denominator. -/
theorem BaseEstimate.baseBig (hg : BaseEstimate h W) : BaseBig h W := by
  obtain ⟨N,hN,_,_⟩ := baseFamily h W hg
  obtain ⟨T,hT⟩ := Deng.SatSingular.Translate.fixed_edge_family
    (N := N) W.snc (hg.uniform_frames h W hN) (fun n ↦ (hN n).polar h W)
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventually_big_from_edge h W T)).exists
  exact ⟨n,N n,hn,hN n,hb _ (hN n) (hT n)⟩

/-- Any fixed subtraction is allowed along the entire tail, for any markings. -/
theorem BaseEstimate.eventually_big (hg : BaseEstimate h W) (Q : W.T.X.Line) :
    ∀ᶠ n : ℕ in atTop, ∀ A : W.T.X.Line, BasePower h W n A → Big (A / Q) := by
  filter_upwards [eventual_base_power h W hg (hg.baseBig h W) Q] with n hn A ha
  obtain ⟨B,hb,hbig⟩ := hn
  obtain ⟨u,hu⟩ := BasePower.unique h W hb ha
  exact hbig.of_isomorphic ⟨u,by rw [← mul_div_assoc,hu]⟩

variable (r : F.Restriction)

theorem BaseEstimate.eventual_twisted (hg : BaseEstimate h W) :
    ∀ᶠ n : ℕ in atTop, ∃ A : W.T.X.Line, BasePower h W n A ∧ Big (A / boundaryLine W.edge) ∧
      ∀ (l : ℕ) (start : FiniteImage (F.C.loopGroup r.b)),
        ∃ T : r.Twisted W A l, T.s = 1 ∧ T.q.map.ker ≤ start.map.ker :=
  GriffithsPatch.eventual_twisted h W r hg (hg.baseBig h W)

theorem BaseEstimate.model_for_tensor (hg : BaseEstimate h W)
    (weight : ℕ → ℕ) (start : FiniteImage (F.C.loopGroup r.b)) :
    ∀ᶠ n : ℕ in atTop, ∃ (A : W.T.X.Line) (T : r.Twisted W A (weight n)),
      BasePower h W n A ∧ T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
      Big (T.B.twist A (weight n)) ∧ Big (T.B.twist A (weight n) / boundaryLine T.B.boundary.divisor) ∧
      ∃ X : F.SectionModel (weight n), X.W = W ∧ HEq X.D A ∧ HEq X.T T :=
  GriffithsPatch.model_for_tensor h W r hg (hg.baseBig h W) weight start

#print axioms BaseEstimate.baseBig
#print axioms BaseEstimate.eventually_big
#print axioms BaseEstimate.eventual_twisted
#print axioms BaseEstimate.model_for_tensor
end SelectedFrame.GriffithsPatch
end Positive.Active
end
