import DengAnalyticWindow
import WholeMarkedEnumeration

/-! # One analytic grading suffices on a selected refinement

The analytic conditions in this file remain obligations, not part of the
input to the enumerating algorithm. In particular `AnalyticTest` is not
claimed for arbitrary local lifts. In its construction, the algebraic
blocks, initial map, terminal index, saturation and terminal comparison
are all fixed by the analytic grading and its top marking.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "F₁" => frames (X.T.B.Z.holLine cxPt D₁⁻¹)
local notation "Δ₁" => X.T.B.μ.hom ⁻¹' X.W.edge
open Deng.AlgebraicBlocks Deng.BlockRead
variable {T : AnalyticGrading (Y := X.T.B.Z) X.T.B.boundary.divisor l}
    (c : X.BlockComparison h T A)


/-- A test on the original sheet. In dimension at most one the last
disjunction is automatic. No determinant comparison on discs is needed. -/
def LocalTest (M : Model V) : Prop :=
  ∃ (ι : Type) (C : GramCover Δ₁ D₁⁻¹ R₁ ι), A.Reads hu c C M ∧ C.Diagonals ∧
    (topologicalKrullDim X.T.B.Z.X ≤ 1 ∨ ∃ B, FixedCollars Δ₁ D₁⁻¹ B)

theorem block_of_localTest (ht : A.LocalTest hu c M) : X.BlockDet := by
  obtain ⟨ι,C,hi,he,hd | ⟨B,hB'⟩⟩ := ht
  · exact A.block_of_reads_curve hu c C hi he hd
  · exact A.block_of_reads hu c C hi he hB'

/-- Separate the test from any free choice of algebraic realization. -/
def AnalyticTest (X : F.SectionModel (l+1)) (h : PureFrameGrading.Compatible b G F.A F.q) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (hu : UpperPower h X.W n X.D)
    (T : AnalyticGrading (Y := X.T.B.Z) X.T.B.boundary.divisor l) (hm : X.TopFrames h T n)
    (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V) (_ : FiniteDimensional ℂ V)
    (M : Model V), let A' := X.algebraicBlocks h T hm
                   A'.1.LocalTest hu A'.2 M

theorem block_of_analytic (ht : AnalyticTest X h) : X.BlockDet := by
  obtain ⟨n,_,hu,T,hm,V,hV,hC,hF,M,ht⟩ := ht
  let A' := X.algebraicBlocks h T hm
  exact A'.1.block_of_localTest hu A'.2 (M := M) ht

theorem target_of_analytic (ht : AnalyticTest X h) : Whole.HypothesisCut.OpenTarget X.T.A :=
  Whole.HypothesisCut.open_of_blocks (block_of_analytic ht)

#print axioms block_of_localTest
#print axioms block_of_analytic
#print axioms target_of_analytic
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
