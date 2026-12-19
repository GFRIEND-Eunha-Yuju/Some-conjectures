import DengWindowLast
import DengGramMarked

/-! # The terminal projected rank, before and after saturation

The span is taken after base change and evaluation. Its inclusion only uses
the factorization through saturation: tensoring need not preserve the
inclusion on fibres. In particular, this supplies a sufficient test using
the original columns even at points where saturation changes the image.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.Deng.SatSingular.GramImage
open GramTransition BlockRead TorsionDet
variable {Z : SchFT ℂ} [IsIntegral Z.X] {D : Set Z.X}
    {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
    {E N : ModSh.{0,0,0} Z.X.𝒪} (j : E.Hom N)
    (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)

theorem fibreSpan_mono {S T : N.Sub} (hst : S ≤ T) (p : Off D) :
    fibreSpan u J S p ≤ fibreSpan u J T p := by
  unfold fibreSpan
  rw [read_span, read_span]
  apply Submodule.span_mono
  rintro _ ⟨v, rfl⟩
  exact ⟨⟨v.val, ModSh.Sub.le_def.mp hst _ v.property⟩, rfl⟩

theorem fibreSpan_le_saturated (p : Off D) :
    fibreSpan u J j.range p ≤ fibreSpan u J (saturation j) p := by
  apply fibreSpan_mono
  apply ModSh.Sub.le_def.mpr
  rintro x _ ⟨v,rfl⟩
  exact (toSaturation j x v).property

theorem rank_le_saturated (p : Off D) [FiniteDimensional ℂ (H p)] :
    finrank ℂ (fibreSpan u J j.range p) ≤ finrank ℂ (fibreSpan u J (saturation j) p) :=
  Submodule.finrank_mono (fibreSpan_le_saturated j u J p)

/-- A bound checked on the original image transfers without assuming that
base change preserves the sheaf monomorphism. -/
theorem rank_bound_saturated {r : ℕ} (p : Off D) [FiniteDimensional ℂ (H p)]
    (hi : r ≤ finrank ℂ (fibreSpan u J j.range p)) :
    r ≤ finrank ℂ (fibreSpan u J (saturation j) p) :=
  hi.trans (rank_le_saturated j u J p)

#print axioms rank_bound_saturated
#print axioms fibreSpan_mono
#print axioms rank_le_saturated
end Positive.Active.Deng.SatSingular.GramImage

namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
  WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 650000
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
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "N₁" => Chain.piece (Chain.ofGrading C₁) k₁
local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "ι₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁))
  (ModSh.Sub.subtype K₁)
open Deng.AlgebraicBlocks Deng.BlockRead Deng.SatSingular.GramImage
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒮" => X.r.generalSystem h X.T.B
local notation "hK" => ModSh.FP.ft (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB)
local notation "hrK" => X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "T₀" => X.weightFlag h j hb ht
local notation "d₀" => X.windowActive h j hb ht
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (c : X.BlockComparison h ((X.weightFlag h j hb ht).grading ha (X.windowActive h j hb ht)) A)

/-- The terminal comparison for the actual active arrows. -/
def windowMatch : Matched (T₀).block (fun i ↦ ((d₀) i).glue) k₁ θ₁ := by
  delta weightFlag at ha c ⊢
  exact A.weightMatch hu j hb ht ha (d₀) c

#print axioms windowMatch
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
