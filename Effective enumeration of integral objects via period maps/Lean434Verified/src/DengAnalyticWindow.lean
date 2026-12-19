import DengAnalyticRead
import DengAlgebraicBlocks

/-! # The terminal determinant from analytic data on the resolved sheet

The index used to test the metric is computed from the initial map. Both
blocks of its outgoing arrow are identified by the same descent. The
cover may be taken on a separate modification, without changing that
index or taking the saturation a second time on the modification.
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

def terminal : Matched T.P (fun i => (T.θ i).glue) k₁ θ₁ :=
  lastMatch T.P (fun i => (T.θ i).glue) A.Q hQ A.θ c.u c.bc c.arrows i₁ hi₁

local notation "W₁" => A.terminal hu c

/-- The analytic kernel on the actual sheet contains the local module
used to make the determinant columns, including at a rank drop. -/
theorem terminal_kernel (x : X.T.B.Z.ratPt) :
    localImage (W₁).u x S₁ ≤ LinearMap.ker (outgoing T.P (fun i => (T.θ i).glue) (W₁).index x) :=
  (W₁).local_le_ker x (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB)

def Reads {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι) (M : Model V) : Prop :=
  ∀ y : X.T.B.Z.ratPt, y.val.support ∉ Δ₁ → ∃ i, y ∈ C.region i ∧
    (W₁).AnalyticAtPoint M S₁ R₁ y (C.mat i) y

theorem block_of_reads {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : A.Reads hu c C M) (he : C.Diagonals) {B : X.T.B.Z.X.Line}
    (hw : FixedCollars Δ₁ D₁⁻¹ B) : X.BlockDet :=
  A.block_of_gram_cover hu C ((W₁).interior (ρ := id) hi) he hw

theorem block_of_reads_curve {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : A.Reads hu c C M) (he : C.Diagonals) (hdim : topologicalKrullDim X.T.B.Z.X ≤ 1) :
    X.BlockDet :=
  A.block_of_gram_cover_curve hu C ((W₁).interior (ρ := id) hi) he hdim

theorem block_of_modified_reads {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π]
    [IsIntegral Z.X] (g : Z ⟶ X.T.B.Z) (hg : Birat g.hom)
    {J' : Z.X.IdealSheafData} (hJ : J'.IsCartier)
    {D : Set Z.X} (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    {ι : Type} (C : GramCover D (g.hom.lineMap D₁⁻¹ / cartierLine J') R₁ ι)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → ∃ i, y ∈ C.region i ∧
      (W₁).AnalyticAtPoint M S₁ R₁ (g.pt y) (C.mat i) y)
    (he : C.Diagonals) {B : Z.X.Line}
    (hw : FixedCollars D (g.hom.lineMap D₁⁻¹ / cartierLine J') B) : X.BlockDet :=
  A.block_of_modified_gram_cover hu g hg hJ hd hc C ((W₁).interior (ρ := g.pt) hi) he hw

#print axioms terminal
#print axioms terminal_kernel
#print axioms block_of_reads
#print axioms block_of_reads_curve
#print axioms block_of_modified_reads
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
