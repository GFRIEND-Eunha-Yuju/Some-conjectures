import GenusCrossing40

/-! The mixed stratum is independent of tensor power, degree, and rank.
On a surface this leaves only a finite local freeness test. -/
open Filter Topology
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
section AtDegree
variable {Y : SchFT ℂ} {π : Y ⟶ P.O} {m : ℕ}
    (B : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m) (n : ℕ) (k : ℤ)
local notation "Δ" => B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "ℛ" => r.degreeReadings h B n k Set.univ
local notation "Ξ" => (Set.range B.w.hom)ᶜ
local notation "Σₑ" => mixedEdge Δ Ξ

theorem mixedEdge_sheet : IsClosed (Σₑ) ∧ (∀ z ∈ (Σₑ), 1 < Order.coheight z) ∧
    (topologicalKrullDim B.Z.X ≤ 2 → (Σₑ).Finite) := by
  have := LocallyOfFiniteType.isLocallyNoetherian B.Z.π
  have := QuasiCompact.compactSpace_of_compactSpace B.Z.π
  have : AlgebraicGeometry.IsNoetherian B.Z.X := {}
  have hc := mixedEdge_closed B.active_snc.isClosed Ξ
  obtain ⟨p⟩ := exists_off B.snc_w_compl
  have hcod := mixedEdge_codim B.active_snc.isClosed B.snc_w_compl.isClosed
    ⟨p.val.val.support,p.property⟩
  exact ⟨hc,hcod,fun hd ↦ finite_surface_codim hd hc hcod⟩

/-- Neither disjointness nor a condition at any mixed point is used here. -/
theorem degreeReadings_vbAt_outside_mixed (y : B.Z.ratPt) (h₀ : y.val.support ∉ (Σₑ))
    (hm : y.val.support ∈ Δ → r.BoundaryMeridians h B y) : (ℛ).toMod.VBAt y := by
  by_cases hy : y.val.support ∈ Δ
  · exact (r.degreeReadings_freeAt_boundary h B y Set.univ n k isOpen_univ
      (Set.mem_univ _) (hm hy) (mixedEdge_germ B.active_subset_w hy h₀)).vbAt
  obtain ⟨_,ha⟩ := r.degreeReadings_freeAt_off h B n k y hy
  exact ha.vbAt

/-- Conditions at the intersection are tested only on the smaller closed
set. No monodromy assumption is needed there. -/
theorem degreeReadings_model_mixed_iff (x : 𝓟)
    (hm : ∀ y : B.Z.ratPt, y.val.support ∈ Δ → y.val.support ∉ (Σₑ) → r.BoundaryMeridians h B y) :
    Nonempty (Realization (ℛ).toMod) ↔
      (∀ y : B.Z.ratPt, y.val.support ∈ (Σₑ) → (ℛ).toMod.VBAt y) ∧
      (1 < finrank ℂ ((ℛ).valueSpace x) → ∀ y, lineSpan (ℛ).toMod y = ⊤) := by
  rw [r.degreeReadings_model_iff h W B n k x]
  refine and_congr_left' ⟨fun f y hy ↦ f y hy.1,fun f y hy ↦ ?_⟩
  by_cases hz : y.val.support ∈ (Σₑ)
  · exact f y hz
  exact r.degreeReadings_vbAt_outside_mixed h W B n k y hz (fun _ ↦ hm y hy hz)

end AtDegree
end SelectedFrame.Restriction
end Positive.Active
end
