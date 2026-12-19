import TestTerminalData
import TestTPApply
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

open TopologicalSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2600000
local notation "K₀" => graphKilled (h := h) (T := T) (n := n)
variable {a : ℕ} {U S : T.B.Z.X.Line}

/-- The chosen analytic block is obtained from the same realised arrows as
the given order. The bad locus and weight are outputs, not extra hypotheses. -/
theorem AtOrder.graph_data (ho : AtOrder (h := h) (T := T) (n := n) a U S) :
    ∃ (d : ℕ) (bad : Set T.B.Z.X) (ψ : T.B.Z.ratPt → ℝ),
      Data (ℛ d).hodgeRead ((K₀) d) a S⁻¹ bad ψ := by
  obtain ⟨m,_,A,f,N,j,u,hi,_,_,_,_,hf,_,_,_,_,hl,_,_,_,_,_,_,hv,rfl,rfl,rfl⟩ := ho
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  let Q := lastMatch (Y := T.B.Z) (M := 𝒦) (l := m) (fun j ↦ (ℛ j.val).toMod)
    (fun j ↦ ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue)
    (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f (fun j ↦ (A j).u) (fun j ↦ (A j).bc) hf (u.comp j) hi
  obtain ⟨ψ,hψ⟩ := graphLastWeight_data (T := T) (n := n) (h := h) (m := m) B (u.comp j) hi hl hv Q
  exact ⟨Q.index.val,_,ψ,hψ⟩

/-- A failed sheet forces an actual infinite irreducible locus on which
restriction fails. It lies either in the edge or entirely in the rank drop. -/
theorem AtOrder.restriction_obstruction (ho : AtOrder (h := h) (T := T) (n := n) a U S)
    (hn : ¬ r.HasSheet) :
    ∃ Z : Set T.B.Z.X, IsClosed Z ∧ IsIrreducible Z ∧ Z.Infinite ∧
      (Z ⊆ Δ ∨ (¬ Z ⊆ Δ ∧ ∀ x ∈ Z, 1 < Order.coheight x)) ∧
      ¬ Approximable ((boundaryIdeal Z).subschemeι.lineMap S⁻¹) := by
  obtain ⟨d,bad,ψ,hdata⟩ := ho.graph_data
  by_contra hc
  apply hn
  refine (ho.sheet_of_graph hdata ?_ ?_).2
  · intro Z hz hi hs hinf
    exact Classical.byContradiction fun hno ↦ hc ⟨Z,hz,hi,hinf,Or.inl hs,hno⟩
  · intro Z hz hi hs _ hr hinf
    exact Classical.byContradiction fun hno ↦ hc ⟨Z,hz,hi,hinf,Or.inr ⟨hs,hr⟩,hno⟩

/-- For surfaces only the original edge remains. -/
theorem AtOrder.surface_of_edge (ho : AtOrder (h := h) (T := T) (n := n) a U S)
    (dim : topologicalKrullDim T.B.Z.X ≤ 2)
    (hb : ∀ Z : Set T.B.Z.X, IsClosed Z → IsIrreducible Z → Z ⊆ Δ → Z.Infinite →
      Approximable ((boundaryIdeal Z).subschemeι.lineMap S⁻¹)) : Big (canonical T.B.Z.π) ∧ r.HasSheet := by
  obtain ⟨d,bad,ψ,hdata⟩ := ho.graph_data
  have hf := finite_of_codim_two_surface (Z := T.B.Z) dim hdata.closed hdata.codim
  exact ho.sheet_of_graph hdata hb (fun _ _ _ _ hs _ hinf ↦ (hinf (hf.subset hs)).elim)

#print axioms AtOrder.graph_data
#print axioms AtOrder.restriction_obstruction
#print axioms AtOrder.surface_of_edge
end Saturated
end SelectedFrame.Restriction
end Positive.Active
end
