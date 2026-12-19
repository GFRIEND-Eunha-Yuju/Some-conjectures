import DengBaseLine
import WholeMinimalWindow

/-! # Selecting the sheet after the tensor exponent

A strictly positive degree of the marked base family which is big suffices.
Once the exponent is large, one needs only depth `weight + 1`, even if the
weight is itself a function of the exponent. The count is on the original
local system; the selected finite quotient refines an arbitrary given one.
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

/-- Only one positive degree on the original window, not asymptotics or any
property of a modification of a cover. This is a separate geometric input. -/
def BaseBig : Prop := ∃ (d : ℕ) (A : W.T.X.Line), 0 < d ∧ BasePower h W d A ∧ Big A

theorem eventual_base_power (hg : BaseEstimate h W) (hb : BaseBig h W) (Q : W.T.X.Line) :
    ∀ᶠ n : ℕ in atTop, ∃ A : W.T.X.Line, BasePower h W n A ∧ Big (A / Q) := by
  obtain ⟨N,hN,_,he⟩ := baseFamily h W hg
  obtain ⟨d,A,hd,hA,hb⟩ := hb
  have h' := he.mp ⟨d,hd,hb.of_isomorphic (BasePower.unique h W hA (hN d))⟩ Q
  filter_upwards [h'] with n hn using ⟨N n,hN n,hn⟩

variable (r : F.Restriction)

/-- Uniformity in `l` and in the starting quotient is inside `eventually`.
The order in which choices are made here is essential for tensor powers. -/
theorem eventual_twisted (hg : BaseEstimate h W) (hb : BaseBig h W) :
    ∀ᶠ n : ℕ in atTop, ∃ A : W.T.X.Line, BasePower h W n A ∧ Big (A / boundaryLine W.edge) ∧
      ∀ (l : ℕ) (start : FiniteImage (F.C.loopGroup r.b)),
        ∃ T : r.Twisted W A l, T.s = 1 ∧ T.q.map.ker ≤ start.map.ker := by
  filter_upwards [eventual_base_power h W hg hb (boundaryLine W.edge)] with n hn
  obtain ⟨A,ha,hb⟩ := hn
  refine ⟨A,ha,hb,fun l start => ?_⟩
  obtain ⟨q,U,π,B,le,sep,free,real,tf⟩ := r.deep_model W.tori.hs W.tori.support ((l+1)*1) start
  have hp : Big (A ^ 1 / boundaryLine W.edge) := by rwa [pow_one]
  exact ⟨⟨1,one_pos,q,U,π,B,sep,free,real,tf,
    fun _ hk => B.twist_big W.snc.nc one_pos hp (Nat.mul_le_mul_right 1 hk)⟩,rfl,le⟩

theorem model_for_tensor (hg : BaseEstimate h W) (hb : BaseBig h W)
    (weight : ℕ → ℕ) (start : FiniteImage (F.C.loopGroup r.b)) :
    ∀ᶠ n : ℕ in atTop, ∃ (A : W.T.X.Line) (T : r.Twisted W A (weight n)),
      BasePower h W n A ∧ T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
      Big (T.B.twist A (weight n)) ∧ Big (T.B.twist A (weight n) / boundaryLine T.B.boundary.divisor) ∧
      ∃ X : F.SectionModel (weight n), X.W = W ∧ HEq X.D A ∧ HEq X.T T := by
  filter_upwards [eventual_twisted h W r hg hb] with n hn
  obtain ⟨A,ha,_,ht⟩ := hn
  obtain ⟨T,hs,hle⟩ := ht (weight n) start
  obtain ⟨ι,hι,g,hg⟩ := T.B.proj.embedding
  let _ := Fintype.ofFinite ι
  exact ⟨A,T,ha,hs,hle,T.two_big.1,T.two_big.2,
    ⟨r,W,A,T,⟨ι,_,(Fintype.equivFin ι).symm,g,hg⟩⟩,rfl,HEq.rfl,HEq.rfl⟩

#print axioms eventual_base_power
#print axioms eventual_twisted
#print axioms model_for_tensor
end SelectedFrame.GriffithsPatch
end Positive.Active
end
