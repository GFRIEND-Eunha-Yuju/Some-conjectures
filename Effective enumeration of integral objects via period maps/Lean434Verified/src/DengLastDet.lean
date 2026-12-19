import DengCanonicalDet
import DengImageTerminal
import DengGradingTop

/-! # Intrinsic determinant test on the chosen deep sheet

The rank, image, dual line, and exterior map are all constructed, for the
unique last nonzero iterate of the specified starting morphism. Positivity
concerns one line, not the full Higgs kernel or all possible iterations.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.EffectiveVojta
open Set Filter Topology CategoryTheory.Limits Bridge434.Cech Bridge434.Jac
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame
open Deng Deng.KernelSym Higgs OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {Λ : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H Λ f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ}

namespace Restriction.Twisted
variable (T : r.Twisted W D l) {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "R₁" => T.lastRank C i hi hlen hb
local notation "I₁" => T.lastImage C i hi hlen hb
local notation "A₁" => T.B.twist D l

/-- The double dual of the torsion-free maximal wedge, including at the boundary. -/
def lastDet : T.B.Z.X.Line := TorsionDet.detLine T.B.Z.π
  (T.lastImage_fp C i hi hlen hb).ft (r := R₁) rfl

local notation "L₁" => T.lastDet C i hi hlen hb

def lastWedge : ((I₁).exterior R₁).Hom (L₁).toMod :=
  TorsionDet.detMap T.B.Z.π (T.lastImage_fp C i hi hlen hb).ft (r := R₁) rfl

theorem lastWedge_ne : T.lastWedge C i hi hlen hb ≠ 0 :=
  TorsionDet.detMap_ne T.B.Z.π (T.lastImage_fp C i hi hlen hb).ft (r := R₁) rfl

theorem big_of_residual (h : Big (A₁ ^ R₁ / L₁)) : Big (canonical T.B.Z.π) :=
  T.big_of_lastDet C i hi hlen hb (T.lastWedge C i hi hlen hb)
    (T.lastWedge_ne C i hi hlen hb) h

/-- A single strict rational slope is sufficient; no fixed denominator. -/
theorem big_of_det_slope {b d : ℕ} (hs : b < R₁ * d)
    (h : Approximable (A₁ ^ b / L₁ ^ d)) : Big (canonical T.B.Z.π) :=
  T.big_of_residual C i hi hlen hb (residual_of_approximable (T.big l (Nat.le_succ l)) hs h)

theorem big_of_det_dual (h : Approximable L₁⁻¹) : Big (canonical T.B.Z.π) :=
  T.big_of_det_slope C i hi hlen hb (b := 0) (d := 1)
    (by simpa only [mul_one] using T.lastRank_pos C i hi hlen hb)
    (by simpa only [pow_zero, pow_one, one_div] using h)

/-- This analytic sufficient condition is global on the smooth projective model. -/
theorem big_of_det_metric {ω : KForm (T.B.Z.pt cxPt)}
    (h : SmoothMetric.Weak (T.B.Z.holLine cxPt L₁⁻¹) ω) : Big (canonical T.B.Z.π) :=
  T.big_of_det_dual C i hi hlen hb (SmoothMetric.approximable_of_weak T.B.Z cxPt h)

theorem big_of_det_negative {η : Form (T.B.Z.pt cxPt)}
    (h : (frames (T.B.Z.holLine cxPt L₁)).HasMetric η) (hp : SmoothMetric.Semipositive (-η)) :
    Big (canonical T.B.Z.π) :=
  T.big_of_det_dual C i hi hlen hb (SmoothMetric.approximable_inv_of_seminegative T.B.Z cxPt h hp)

#print axioms lastWedge_ne
#print axioms big_of_residual
#print axioms big_of_det_slope
#print axioms big_of_det_dual
#print axioms big_of_det_metric
#print axioms big_of_det_negative
end Restriction.Twisted

/-- When the grading is supplied by the actual blocks, the length and the
last local freeness proof come from those blocks. No additional kernel data
or choice of a test morphism enters the statement. -/
theorem SectionModel.cut_of_block_det (X : F.SectionModel (l+1))
    {V : ModSh.{0,0,0} X.T.B.Z.X.𝒪} (Q : Fin (l+2) → ModSh.{0,0,0} X.T.B.Z.X.𝒪)
    (hV : V.VB) (e : V.Equiv (ModSh.pi Q))
    (θ : ∀ j : Fin (l+1), (Q j.succ).Hom
      ((Q j.castSucc).tensor (logCotangent X.T.B.Z.π X.T.B.boundary.divisor)))
    (i : (X.T.B.μ.hom.lineMap X.D).toMod.Hom (Q (Fin.last (l+1)))) (hi : i ≠ 0)
    (h : let hQ := vb_of_split hV e
         let C := gradingOfBlocks Q hQ θ
         Approximable (X.T.lastDet C i hi (gradingOfBlocks_spec Q hQ θ).1.le
           (gradingOfBlocks_last_vb Q hQ θ))⁻¹) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  let hQ := vb_of_split hV e
  exact (X.T.hyperplane_iff X.j).mpr (X.T.big_of_det_dual (gradingOfBlocks Q hQ θ) i hi
    (gradingOfBlocks_spec Q hQ θ).1.le (gradingOfBlocks_last_vb Q hQ θ) h)

#print axioms SectionModel.cut_of_block_det
end Positive.Active.SelectedFrame
end
