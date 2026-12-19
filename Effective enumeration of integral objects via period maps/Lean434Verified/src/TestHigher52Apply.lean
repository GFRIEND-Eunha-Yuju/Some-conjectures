import TestHigher52Plucker
import PMEndpoint42

/-! The modification and all normalized frame identities for the *same*
terminal saturation and the same Higgs arrow as in the marked last word. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry.Volume
open Scheme.IdealSheafData Positive.TheoremSix.FibreModification
namespace Positive.Active.Deng.Higher52
open SatSingular SatSingular.ResolveRank44 TorsionDet Higgs.Plucker KernelSym
set_option autoImplicit false
set_option maxRecDepth 6144
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {E N P : ModSh.{0,0,0} X.𝒪}
  {r : ℕ} (π : X ⟶ Sp ℂ) [Smooth π] (hN : N.VB)
  (hE : E.FT) (hr : genericRank E = r) (j : E.Hom N) (θ : N.Hom P)
local notation "p₁" => pluckerArrow π hE hr hN.fp j
local notation "M₁" => kernelForms π hN.fp r

/-- Coefficients include their multiplicities. No extra locus is discarded. -/
def Normalized : Prop :=
  ∃ (I : X.IdealSheafData) (Z : Scheme.{0}) (t : Z ⟶ X),
    (∀ x, I.stalk x = (show Ideal (X.Os x) from LinearMap.range ((p₁) x))) ∧
    (∀ x : X, Order.coheight x ≤ 1 → I.stalk x = ⊤) ∧
    Tower t ∧ Smooth (t ≫ π) ∧ (I.comap t).IsCartier ∧ Birat t ∧
    IsIntegral Z ∧ Eff (cartierLine (I.comap t)) ∧
    (∀ x ∉ baseLocus (p₁), x ∈ isoLocus t) ∧
    let B := t.lineMap (detLine π hE hr)⁻¹ / cartierLine (I.comap t)
    ∃ q : (t.map𝒪.pullMod M₁).Hom B.toMod, (∀ z, Surjective (q z)) ∧
      (∀ (z : Z) (w : M₁ (t z)), cartierSection (I.comap t) z *
        (show Z.Os z from q z (t.map𝒪.unitMod M₁ z w)) = t.mapOs z ((p₁) (t z) w)) ∧
      ∀ z, SplitAt π hN t B q θ z

theorem resolved_frames [CompactSpace X] (hP : P.VB) (hθ : ∀ x v, θ x (j x v) = 0)
    (hu : ResolvedMap π (p₁)) : Normalized π hN hE hr j θ := by
  obtain ⟨I,Z,t,hi,h1,ht,hs,hc,hb,hZ,he,hiso⟩ := hu
  have : IsProper t := ht.proper
  have := hb.isDominant
  obtain ⟨q,hq,hm⟩ := remove_fixed_part t (p₁) I hi hc
  exact ⟨I,Z,t,hi,h1,ht,hs,hc,hb,hZ,he,hiso,q,hq,hm,
    split_at π hN hE hr j t _ q θ hP hθ I hi hc hm⟩

#print axioms resolved_frames
end Positive.Active.Deng.Higher52
end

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
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 90000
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
open Deng.SatSingular.GramBound
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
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

open Deng.SatSingular.ResolveRank44
open Deng.Higher52
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000

/-- The pulled-back Higgs equation is an equation in the full stalk even
above the original rank-drop set, for this terminal saturation. -/
theorem graphLast_normalized :
    Normalized T.B.Z.π (hN) (hE) (hr₁) (j₁) (θ₁) := by
  have := QuasiCompact.compactSpace_of_compactSpace T.B.Z.π
  exact resolved_frames T.B.Z.π (hN) (hE) (hr₁) (j₁) (θ₁)
    ((SatKernel.graded_piece_vb_all C hv _).tensor (sncn_of_dim T.B.active_snc).logCot.vb)
    (fun x w ↦ ((T.lastSaturation C i hi hl hv).subtype x w).property)
    (graphLast_resolveRank44 C i hi hl hv)

#print axioms graphLast_normalized
end MatchedData
end Saturated
end SelectedFrame.Restriction
end Positive.Active
end
