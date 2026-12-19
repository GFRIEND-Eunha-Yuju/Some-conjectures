import PMKernel42

/-! Construct the weight on the actual saturation at the terminal degree. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open Filter Topology Function
set_option maxRecDepth 6144
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 450000
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
section Saturated
open Deng.SatSingular GramTransition GramImage OpenRank
open ImmersedPolarized Q478.Twelve.PolarizedDifferential Deng.FilteredReadings.Coframe
open Deng.SatSingular.GramBound
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
local notation "H₀" => r.readingHiggs h T.B n
set_option quotPrecheck false in
local notation "𝒜" => fun j : Fin (m+2) ↦ (ℛ j.val).toMod
set_option quotPrecheck false in
local notation "δ" => fun j : Fin (m+1) ↦ ((adjacent_log_actions (r := r) (h := h)
    (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue
open Deng.SatSingular.GraphKernel
local notation "φ" => T.B.Z.π.anHolMap cxPt

section MatchedData
set_option backward.isDefEq.respectTransparency true
variable {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hl : (Chain.ofGrading C).p₀ ≤ l)
    (hv : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C) i hi
local notation "θ₁" => Chain.θ (Chain.ofGrading C) k₁
local notation "R₁" => T.lastRank C i hi hl hv
local notation "D₁" => T.lastSatDet C i hi hl hv
local notation "e₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) (T.lastInclusion C i hi hl hv)
local notation "S₁" => saturation (e₁)
local notation "j₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) (ModSh.Sub.subtype (T.lastSaturation C i hi hl hv))
local notation "hN" => SatKernel.graded_piece_vb_all C hv k₁
set_option quotPrecheck false in
local notation "hE" => (T.lastSaturation_fp C i hi hl hv).ft
local notation "hr₁" => T.lastSaturation_rank C i hi hl hv

/-- Only stalk-level inclusion in the actual algebraic kernel is needed. -/
theorem lastWeight_data {B : ModSh.{0,0,0} (HolSheaf T.B.Z.ratPt)}
    {H' : Off Δ → Type} [∀ p, NormedAddCommGroup (H' p)]
    [∀ p, InnerProductSpace ℂ (H' p)] [∀ p, FiniteDimensional ℂ (H' p)]
    (u : ModSh.Map (φ) ((Chain.ofGrading C).piece k₁) B)
    (J' : Readout B H') (K : ∀ p : Off Δ, B p.val → Prop)
    (hu : u.IsBC) (hd : ∀ p : Off Δ, Detects (J' p))
    (hk : ∀ (p : Off Δ) (w : (Chain.ofGrading C).piece k₁ p.val.val.support),
      (θ₁) p.val.val.support w = 0 → K p (u p.val w))
    (hb : ∀ y : T.B.Z.ratPt, ∀ a : Equation Δ y, ∀ v : B.Raw, B.RegAt y v →
      Slow (punct Δ y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J' p (v p.val)‖)) :
    ∃ ψ, GraphKernel.Data J' K R₁ (D₁)⁻¹ (rankBad u J' (S₁) R₁) ψ := by
  have hR : genericRank (S₁).mod = R₁ :=
    saturation_rank (e₁) (((θ₁).ker.subtype_injective _).comp
      (T.lastInclusion_injective C i hi hl hv _))
  have hc := saturated_rankBad_codim u J' hu hd (e₁) (hN) hR
  refine ⟨_,data_of_saturation J' K (j₁) u (S₁) (hE) (hr₁) (hN)
    T.B.active_snc.isClosed T.B.active_snc.isCartier (T.lastSaturation_ambient C i hi hl hv)
    hc ?_ hb⟩
  intro p w
  exact hk p ((j₁) p.val.val.support w)
    ((T.lastSaturation C i hi hl hv).subtype p.val.val.support w).property


set_option maxHeartbeats 580000 in
theorem graphLastWeight_data (Q : Matched (Y := T.B.Z) (M := 𝒦) (𝒜) (δ) k₁ (θ₁)) :
    ∃ ψ, GraphKernel.Data (ℛ Q.index.val).hodgeRead
      (graphKilled (r := r) (h := h) (n := n) (T := T) Q.index.val) R₁ (D₁)⁻¹
      (rankBad Q.u (ℛ Q.index.val).hodgeRead (S₁) R₁) ψ := by
  refine lastWeight_data (T := T) C i hi hl hv Q.u (ℛ Q.index.val).hodgeRead
    (graphKilled (T := T) (h := h) (n := n) Q.index.val) Q.source
    (r.degreeReadings_hodge_detects h T.B n Q.index.val) ?_ (ℛ Q.index.val).hodgeRead_slow
  intro p w hw
  refine graph_outgoing_read_zero (r := r) (T := T) (h := h) (n := n) Q.index ⟨p,trivial⟩ (Q.u p.val w) ?_
  exact Q.outgoing_zero p.val w hw
#print axioms graphLastWeight_data
end MatchedData
end Saturated
end SelectedFrame.Restriction
end Positive.Active

end
