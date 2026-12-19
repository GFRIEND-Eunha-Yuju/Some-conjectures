import DengMarkedBlocks
import DengSheetBig
import DengBasePositive

/-! # Uniform deep models from one marked big degree

Tensor exponents may be restricted to a cofinal arithmetic progression.
The required depth can grow with the exponent, the starting quotient is
not fixed in advance, and the base estimates are one-sided. -/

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
namespace SelectedFrame.Restriction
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

open GriffithsPatch OAI.NumberTheory.EffectiveVojta Bridge434.Jac
attribute [local instance] WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc
  SheetModel.integral SheetModel.proj SheetModel.smooth

/-- A choice of `s = 1` for each sufficiently large multiple, without
assuming `BaseEstimate`, the existence of the other degrees, or inverse
bounds for the frames of the original big line. -/
theorem upper_multiples (hb : UpperBig h W) :
    ∃ (n : ℕ) (U : W.T.X.Line), 0 < n ∧ UpperPower h W n U ∧ Big U ∧
      ∀ᶠ k : ℕ in atTop, 0 < k ∧ UpperPower h W (n*k) (U^k) ∧
        Big (U^k / boundaryLine W.edge) ∧
        ∀ (r : F.Restriction) (l : ℕ) (start : FiniteImage (F.C.loopGroup r.b)),
          ∃ T : r.Twisted W (U^k) l, T.s = 1 ∧ T.q.map.ker ≤ start.map.ker := by
  obtain ⟨n,U,hn,hu,hb⟩ := hb
  refine ⟨n,U,hn,hu,hb,?_⟩
  have := QuasiCompact.compactSpace_of_compactSpace W.T.π
  have := quasiSeparatedSpace_of_quasiSeparated W.T.π
  filter_upwards [eventually_gt_atTop 0, eventually_big_log hb (boundaryLine W.edge)] with k hk hb'
  refine ⟨hk,UpperPower.pow h W hu hk,hb'.2.1,?_⟩
  intro r l start
  obtain ⟨q,A,π,B,le,sep,free,real,tf⟩ := r.deep_model W.tori.hs W.tori.support ((l+1)*1) start
  have hp : Big ((U^k) ^ 1 / boundaryLine W.edge) := by rw [pow_one]; exact hb'.2.1
  exact ⟨⟨1,one_pos,q,A,π,B,sep,free,real,tf,
    fun _ hi => B.twist_big W.snc.nc one_pos hp (Nat.mul_le_mul_right 1 hi)⟩,rfl,le⟩

/-- `MarkedTest` leaves exactly the marked base line, the algebraic blocks
with their top mark, and the dense metric comparison as inputs. -/
def MarkedTest {l : ℕ} (X : F.SectionModel (l+1)) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (hu : UpperPower h X.W n X.D) (A : X.MarkedGrading h n),
    A.DiscComparison hu

theorem marked_block {l : ℕ} {X : F.SectionModel (l+1)} (ht : MarkedTest h X) :
    X.BlockDet := by
  obtain ⟨n,_,hu,A,hd⟩ := ht
  exact A.block hu hd

/-- After choosing the degree, every depth and every starting quotient
admit a sheet. The remaining graded comparison is tested just on this
sheet, simultaneously for the same initial arrow and last image. -/
theorem choose_marked (hb : UpperBig h W) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ k : ℕ in atTop, 0 < k ∧
      ∀ (r : F.Restriction) (l : ℕ) (start : FiniteImage (F.C.loopGroup r.b)),
        ∃ (U : W.T.X.Line) (T : r.Twisted W U (l+1)) (j : ProjectiveEmbedding T.B.Z.π)
          (hu : UpperPower h W (n*k) U),
          T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
          let X : F.SectionModel (l+1) := ⟨r,W,U,T,j⟩
          (∀ A : X.MarkedGrading h (n*k), A.DiscComparison hu →
            X.BlockDet ∧ CanonicalCut T.B.Z (pullLine j) ∧ r.HasSheet) := by
  obtain ⟨n,U,hn,_,_,he⟩ := upper_multiples h W hb
  refine ⟨n,hn,?_⟩
  filter_upwards [he] with k hk
  obtain ⟨hk,hu,_,ht⟩ := hk
  refine ⟨hk,fun r l start => ?_⟩
  obtain ⟨T,hs,hle⟩ := ht r (l+1) start
  obtain ⟨ι,hι,g,hg⟩ := T.B.proj.embedding
  let _ := Fintype.ofFinite ι
  let j : ProjectiveEmbedding T.B.Z.π := ⟨ι,_,(Fintype.equivFin ι).symm,g,hg⟩
  refine ⟨U^k,T,j,hu,hs,hle,?_⟩
  intro X A hd
  have hdet := A.block hu hd
  exact ⟨hdet,hdet.cut,T.hasSheet_of_section j hdet.cut⟩

/-- In dimension one the base bigness step follows from the gauge alone. -/
theorem upper_big_curve (hg : BaseEstimate h W) {x : W.T.ratPt} (hx : cdim x = 1) : UpperBig h W :=
  upper_of_big h W (baseBig_of_curve h W hg hx)

#print axioms upper_multiples
#print axioms marked_block
#print axioms choose_marked
#print axioms upper_big_curve
end SelectedFrame.Restriction
end Positive.Active
end
