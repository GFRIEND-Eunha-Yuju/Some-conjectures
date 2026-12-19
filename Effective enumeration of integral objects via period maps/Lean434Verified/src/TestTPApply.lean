import TestTPActual
import PMEndpoint42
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
open Filter
open Deng.SatSingular OAI.NumberTheory.Vojta.Geometry.Numerical
section
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
local notation "H₀" => r.readingHiggs h T.B n
open Deng.SatSingular.GraphKernel TopologicalSpace
local notation "K₀" => graphKilled (h := h) (T := T) (n := n)
variable {a : ℕ} {U S : T.B.Z.X.Line} {bad : Set T.B.Z.X} {ψ : T.B.Z.ratPt → ℝ}

/-- The natural degree used by the actual finite chain. -/
theorem graph_kernel_test (d a : ℕ) (x : Off Δ) :
    KernelTest (ℛ d).hodgeRead ((K₀) d) a x :=
  r.degree_kernel_test h T.B n (d : ℤ) a x

/-- On the actual sheet no curvature or comparison hypothesis remains.
The restriction tests refer only to the original edge and rank drop locus. -/
theorem graph_kernel_approximable {d : ℕ}
    (hdata : Data (ℛ d).hodgeRead ((K₀) d) a S⁻¹ bad ψ)
    (hb : ∀ Z : Set T.B.Z.X, IsClosed Z → IsIrreducible Z → Z ⊆ Δ → Z.Infinite →
      Approximable ((boundaryIdeal Z).subschemeι.lineMap S⁻¹))
    (hr : ∀ Z : Set T.B.Z.X, IsClosed Z → IsIrreducible Z → ¬ Z ⊆ Δ → Z ⊆ bad →
      (∀ x ∈ Z, 1 < Order.coheight x) → Z.Infinite →
      Approximable ((boundaryIdeal Z).subschemeι.lineMap S⁻¹)) : Approximable S⁻¹ :=
  hdata.approximable T.B.active_snc.isClosed (exists_off_snc T.B.active_snc)
    (fun x _ ↦ graph_kernel_test (h := h) (T := T) (n := n) d a x) hb hr

theorem graph_kernel_surface {d : ℕ}
    (hdata : Data (ℛ d).hodgeRead ((K₀) d) a S⁻¹ bad ψ)
    (dim : topologicalKrullDim T.B.Z.X ≤ 2)
    (hb : ∀ Z : Set T.B.Z.X, IsClosed Z → IsIrreducible Z → Z ⊆ Δ → Z.Infinite →
      Approximable ((boundaryIdeal Z).subschemeι.lineMap S⁻¹)) : Approximable S⁻¹ :=
  hdata.surface T.B.active_snc.isClosed (exists_off_snc T.B.active_snc) dim
    (fun x _ ↦ graph_kernel_test (h := h) (T := T) (n := n) d a x) hb

/-- Same order and same saturated determinant throughout. -/
theorem AtOrder.sheet_of_graph {d : ℕ} (ho : AtOrder (h := h) (T := T) (n := n) a U S)
    (hdata : Data (ℛ d).hodgeRead ((K₀) d) a S⁻¹ bad ψ)
    (hb : ∀ Z : Set T.B.Z.X, IsClosed Z → IsIrreducible Z → Z ⊆ Δ → Z.Infinite →
      Approximable ((boundaryIdeal Z).subschemeι.lineMap S⁻¹))
    (hr : ∀ Z : Set T.B.Z.X, IsClosed Z → IsIrreducible Z → ¬ Z ⊆ Δ → Z ⊆ bad →
      (∀ x ∈ Z, 1 < Order.coheight x) → Z.Infinite →
      Approximable ((boundaryIdeal Z).subschemeι.lineMap S⁻¹)) : Big (canonical T.B.Z.π) ∧ r.HasSheet := by
  have ha : Approximable S⁻¹ := graph_kernel_approximable hdata hb hr
  obtain ⟨m,_,A,f,N,j,u,hi,_,_,_,_,_,_,_,_,_,hl,_,_,_,_,_,_,hv,rfl,rfl,rfl⟩ := ho
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  have hb' := T.big_of_sat_det_dual B (u.comp j) hi hl hv ha
  exact ⟨hb',T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
    T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,hb'⟩

#print axioms graph_kernel_test
#print axioms graph_kernel_approximable
#print axioms graph_kernel_surface
#print axioms AtOrder.sheet_of_graph
end
end SelectedFrame.Restriction
end Positive.Active
end
