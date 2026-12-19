import DengRankBad
import DengWindowExtra
import DengStratumCurve

/-! # Restricting the saturated Gram determinant to a curve

Choose the extra Cartier divisor **after** choosing a point of the image
outside the original boundary and the closed rank-drop locus. The metric is
still measured on the original window. On the source curve we use the reduced
inverse image of the extra divisor; it is finite, even for a ramified map.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.SatSingular
open Kahler Higgs.Plucker
variable {C Z : SchFT ℂ}

namespace GramImage.OpenRank
open GramTransition BlockRead
variable {D : Set Z.X} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
  {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
  {N : ModSh.{0,0,0} Z.X.𝒪} (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)

/-- Keep a specified scheme point, not necessarily the support of a complex point.
The only rank comparison needed on the smaller open follows from the definition
of the closed exceptional locus, without a global rank hypothesis. -/
theorem exists_rank_boundary_at [Smooth Z.π] [IsProjective Z.π] [IrreducibleSpace Z.X]
    (S : N.Sub) (r : ℕ) (hd : IsClosed D) {z : Z.X} (hz : z ∉ D ∪ rankBad u J S r) :
    ∃ F : Set Z.X, IsClosed F ∧ (boundaryIdeal F).IsCartier ∧
      D ∪ rankBad u J S r ⊆ F ∧ z ∉ F ∧
      ∀ p : Off D, p.val.val.support ∉ F → r ≤ finrank ℂ (fibreSpan u J S p) := by
  have ht : IsClosed (D ∪ rankBad u J S r) := hd.union isClosed_closure
  obtain ⟨F, hf, hc, hi, _, hz'⟩ := ExceptionalDivisor.exists_boundary_at (Y := Z)
    (D := D ∪ rankBad u J S r) ht.isOpen_compl Set.Subset.rfl (x := z) hz
  refine ⟨F, hf, hc, hi, hz', fun p hp ↦ le_of_not_gt fun h ↦ ?_⟩
  exact hp (hi (Or.inr (subset_closure ⟨p, h, rfl⟩)))

#print axioms exists_rank_boundary_at
end GramImage.OpenRank

/-- Both the ambient and the pulled-back metric are recorded, with the very
same weight and no condition on restrictions to strata of the extra divisor. -/
def CurveWeight (μ : C ⟶ Z) (T : Set Z.X) (A : Z.X.Line) (φ : Z.ratPt → ℝ) : Prop :=
  ∃ F : Set Z.X, IsClosed F ∧ (boundaryIdeal F).IsCartier ∧ T ⊆ F ∧
    (∃ x : C.X, μ.hom x ∉ F) ∧
    (∀ y : Z.ratPt, y.val.support ∉ F → Good (frames (Z.holLine cxPt A)) φ y) ∧
    SlowAtEdge F A φ ∧ (μ.hom ⁻¹' F).Finite ∧ (boundaryIdeal (μ.hom ⁻¹' F)).IsCartier ∧
    (∀ y : C.ratPt, y.val.support ∉ μ.hom ⁻¹' F →
      Good (frames (C.holLine cxPt (μ.hom.lineMap A))) (φ ∘ μ.pt) y) ∧
    SlowAtEdge (μ.hom ⁻¹' F) (μ.hom.lineMap A) (φ ∘ μ.pt)

variable [Smooth C.π] [ConnectedSpace C.X] {μ : C ⟶ Z} {T F : Set Z.X}
  {A : Z.X.Line} {φ : Z.ratPt → ℝ}

/-- Projectivity of the curve is not needed to restrict the metric. -/
theorem curveWeight_of_boundary (μ : C ⟶ Z) (hdim : topologicalKrullDim C.X ≤ 1)
    (hf : IsClosed F) (hc : (boundaryIdeal F).IsCartier) (hi : T ⊆ F)
    {x : C.X} (hx : μ.hom x ∉ F)
    (hg : ∀ y : Z.ratPt, y.val.support ∉ F → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge F A φ) : CurveWeight μ T A φ := by
  have := C.π.isIntegral_of_smooth
  have hp := hf.preimage μ.hom.continuous
  have he : (μ.hom ⁻¹' F).Finite ∧ (boundaryIdeal (μ.hom ⁻¹' F)).IsCartier := by
    simpa only [compl_compl] using ExceptionalDivisor.curve_compl_of_dense (Y := C)
      hdim hp.isOpen_compl (hp.isOpen_compl.dense ⟨x, hx⟩)
  exact ⟨F, hf, hc, hi, ⟨x, hx⟩, hg, hs, he.1, he.2,
    fun y hy ↦ (hg (μ.pt y) hy).pullback μ, hs.pullback μ hf he.2⟩

namespace GramImage.OpenRank
open GramTransition BlockRead
variable {D : Set Z.X} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
  {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
  {N : ModSh.{0,0,0} Z.X.𝒪} (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)

/-- Choose the divisor from the image, then apply the metric estimate only
on its complement. The weight itself is fixed before choosing the divisor. -/
theorem curveWeight_of_rank [Smooth Z.π] [IsProjective Z.π] [IrreducibleSpace Z.X]
    (S : N.Sub) (r : ℕ) (hd : IsClosed D) (μ : C ⟶ Z) (hdim : topologicalKrullDim C.X ≤ 1)
    (him : ¬ Set.range μ.hom ⊆ D ∪ rankBad u J S r)
    (hw : ∀ F : Set Z.X, D ⊆ F → IsClosed F → (boundaryIdeal F).IsCartier →
      (∀ p : Off D, p.val.val.support ∉ F → r ≤ finrank ℂ (fibreSpan u J S p)) →
      (∀ y : Z.ratPt, y.val.support ∉ F → Good (frames (Z.holLine cxPt A)) φ y) ∧
      SlowAtEdge F A φ) : CurveWeight μ (D ∪ rankBad u J S r) A φ := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp him
  obtain ⟨F, hf, hc, hi, hx', hr⟩ := exists_rank_boundary_at u J S r hd (z := μ.hom x) hx
  obtain ⟨hg, hs⟩ := hw F (fun _ h ↦ hi (Or.inl h)) hf hc hr
  exact curveWeight_of_boundary μ hdim hf hc hi (x := x) hx' hg hs

#print axioms curveWeight_of_rank
end GramImage.OpenRank

/-- Approximation is a consequence on the source, not a boundary input. -/
theorem CurveWeight.approximable [IsProjective C.π] (hw : CurveWeight μ T A φ)
    (hdim : topologicalKrullDim C.X ≤ 1) : Approximable (μ.hom.lineMap A) := by
  obtain ⟨F, hf, _, _, ⟨x, hx⟩, hg, hs, _⟩ := hw
  exact approximable_pullback_curve μ hdim hf (fun h ↦ hx (h ⟨x, rfl⟩)) hg hs

#print axioms curveWeight_of_boundary
#print axioms CurveWeight.approximable
end Positive.Active.Deng.SatSingular

open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
  WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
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
local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "ι₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁))
  (ModSh.Sub.subtype K₁)
open Deng.AlgebraicBlocks Deng.BlockRead Deng.SatSingular.GramImage
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "hK" => ModSh.FP.ft (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB)
local notation "hrK" => X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
set_option backward.isDefEq.respectTransparency true

variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (c : X.BlockComparison h ((X.weightFlag h j hb ht).grading ha (X.windowActive h j hb ht)) A)

open Deng.KernelSym Deng.SatPositive Kahler
local notation "W₁" => A.windowMatch hu j hb ht ha c
open Deng.SatSingular.GramImage.OpenRank
attribute [local irreducible] generalChart generalSystem
local notation "last₀" => Fin.last (l+1)
local notation "upper₀" => j + (Fin.val (last₀) : ℤ) + 1
local notation "J₁" => X.windowRead h j hb ht (BlockRead.Matched.index W₁)
local notation "bad₁" => rankBad (BlockRead.Matched.u W₁) (J₁) S₁ R₁
local notation "g₁" => GramBound.plucker X.T.B.Z.π hK hrK hN (ι₁)
local notation "φ₁" => GramBound.weight (BlockRead.Matched.u W₁) (J₁) (g₁)
variable {C : SchFT ℂ} [Smooth C.π] [ConnectedSpace C.X]

/-- Restrict the actual saturated Plücker weight. The rank-drop set is that
of the saturation in the graded piece, not of the unsaturated image. There
is no condition on the successor of the last window index here. -/
theorem window_rank_restriction
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (μ : C ⟶ Z₁) (hdim : topologicalKrullDim C.X ≤ 1)
    (him : ¬ Set.range μ.hom ⊆ Δ ∪ bad₁) :
    CurveWeight μ (Δ ∪ bad₁) (D₁)⁻¹ (φ₁) :=
  curveWeight_of_rank (W₁).u (J₁) (S₁) (R₁) (X.r.generalSystem h X.T.B).snc.isClosed
    μ hdim him (fun B ↦ X.window_weight_extra h j hb ht (W₁) (ι₁) (S₁) (hK) (hrK) (hN) hj
      (X.T.lastSaturation_ambient C₁ i₁ hi₁ hL hB) (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB)
      (D₂ := B))

/-- No hypothesis on any stratum of the moving Cartier divisor. -/
theorem window_sat_approximable_curve [IsProjective C.π]
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (μ : C ⟶ Z₁) (hdim : topologicalKrullDim C.X ≤ 1)
    (him : ¬ Set.range μ.hom ⊆ Δ ∪ bad₁) :
    Approximable (μ.hom.lineMap (D₁)⁻¹) :=
  (A.window_rank_restriction hu j hb ht ha c hj μ hdim him).approximable hdim

/-- If the image meets a point of coheight at most one off the original
boundary, codimension of the actual rank-drop closure supplies avoidance. -/
theorem window_sat_approximable_of_coheight [IsProjective C.π]
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (μ : C ⟶ Z₁) (hdim : topologicalKrullDim C.X ≤ 1)
    (hx : ∃ x : C.X, μ.hom x ∉ Δ ∧ Order.coheight (μ.hom x) ≤ 1) :
    Approximable (μ.hom.lineMap (D₁)⁻¹) := by
  obtain ⟨x, hx, hle⟩ := hx
  apply A.window_sat_approximable_curve hu j hb ht ha c hj μ hdim
  intro hsub
  have hbad := (hsub ⟨x, rfl⟩).resolve_left hx
  exact (not_lt_of_ge hle) (A.window_rankBad_codim hu j hb ht ha c h0 (μ.hom x) hbad)

#print axioms window_rank_restriction
#print axioms window_sat_approximable_curve
#print axioms window_sat_approximable_of_coheight
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
