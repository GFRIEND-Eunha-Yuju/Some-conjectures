import GenusMixedModels40
import DengGraphOrdinary
import DengDetExtension

/-! # The actual marked order with a common mixed-locus test

The determinant test is on the saturation of the image of the *returned*
chain. It gives a canonical cut, not a generation statement for the kernel.
-/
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
section Adjacent
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {start : FiniteImage (F.C.loopGroup r.b)}
    {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
open ImmersedPolarized Q478.Twelve.PolarizedDifferential
local notation "H₀" => r.readingHiggs h T.B n
local notation "Ξ" => (Set.range T.B.w.hom)ᶜ
local notation "Σₑ" => mixedEdge Δ Ξ

/-- The full output of descent and clearing, with a sufficient positivity
criterion on the same last image. No realization or order is an input. -/
abbrev MarkedOrderSatDet : Prop :=
    ∃ (m : ℕ) (_ : r.graphP₀ h n = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg) (hi : i ≠ 0),
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) ∧
      (∀ y, Function.Injective (i y)) ∧ i.range = saturation i ∧
      (∀ y, Module.IsTorsionFree (T.B.Z.X.𝒪 y) (i.range.quotient y)) ∧
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let C := Chain.ofGrading B
      let k := C.lastOrder i hi
      C.p₀ = r.graphP₀ h n ∧ ∃ hlen : C.p₀ ≤ l, C.Last i k ∧
      (∀ a, C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      (∃ y : 𝓟, r.markedSpan h T.B n k y ≠ ⊥) ∧
      (∀ (y : 𝓟) (u : Tg y.val.val), r.markedSpan h T.B n k y ≤ LinearMap.ker ((H₀) y u)) ∧
      (∀ a, k < a → ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      (∃ u, C.Cleared i T.B.active_snc l k u) ∧
      ∃ hv : (C.piece C.p₀).VB, Approximable (T.lastSatDet B i hi hlen hv)⁻¹ →
        Big (canonical T.B.Z.π) ∧ ∀ j : ProjectiveEmbedding T.B.Z.π, CanonicalCut T.B.Z (pullLine j)

/-- In any dimension, only the mixed locus needs a local freeness test.
Meridians are used only on the rest of the active divisor. -/
theorem GraphDeepChoice.ordinary_at_marked_order_mixed (Q : r.GraphDeepChoice h W n start T)
    (x : 𝓟)
    (hm : ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → y.val.support ∉ (Σₑ) →
      r.BoundaryMeridians h T.B y)
    (hb : ∀ d ≤ r.graphP₀ h n, ∀ y : T.B.Z.ratPt, y.val.support ∈ (Σₑ) → (ℛ d).toMod.VBAt y)
    (hs : ∀ d ≤ r.graphP₀ h n, 1 < finrank ℂ ((ℛ d).valueSpace x) →
      ∀ y, lineSpan (ℛ d).toMod y = ⊤) :
    MarkedOrderSatDet (h := h) (T := T) (n := n) := by
  have hb' (d : ℕ) (hd : d ≤ r.graphP₀ h n) (y : T.B.Z.ratPt) (hy : y.val.support ∈ Δ) :
      (ℛ d).toMod.VBAt y := by
    by_cases hz : y.val.support ∈ (Σₑ)
    · exact hb d hd y hz
    exact r.degreeReadings_vbAt_outside_mixed h W T.B n (d : ℤ) y hz (fun _ ↦ hm y hy hz)
  obtain ⟨m,he,A,f,i,hi,hf,hin,hsa,ht,hp,hl,hLast,hz,hmark,hker,hstop,hclear,hv,_⟩ :=
    Q.ordinary_at_marked_order x hb' hs
  refine ⟨m,he,A,f,i,hi,hf,hin,hsa,ht,hp,hl,hLast,hz,hmark,hker,hstop,hclear,hv,?_⟩
  intro hdet
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  have hbig := T.big_of_sat_det_dual B i hi hl hv hdet
  exact ⟨hbig,fun j ↦ (T.hyperplane_iff j).mpr hbig⟩

variable (T) in
/-- A single finite set of actual complex points, fixed before choosing
any tensor power, degree, or deep graph data. -/
def Twisted.mixedTestPoints (hd : topologicalKrullDim T.B.Z.X ≤ 2) : Finset T.B.Z.ratPt :=
  (((mixedEdge_sheet W T.B).2.2 hd).preimage T.B.Z.support_injective.injOn).toFinset

theorem Twisted.mem_mixedTestPoints (hd : topologicalKrullDim T.B.Z.X ≤ 2)
    (y : T.B.Z.ratPt) : y ∈ T.mixedTestPoints hd ↔ y.val.support ∈ (Σₑ) := by
  unfold Twisted.mixedTestPoints
  exact Set.Finite.mem_toFinset _

/-- The very same finite set is used for all the blocks. The higher-rank
line-span condition remains global. -/
theorem GraphDeepChoice.ordinary_at_marked_order_surface (Q : r.GraphDeepChoice h W n start T)
    (hd : topologicalKrullDim T.B.Z.X ≤ 2) (x : 𝓟)
    (hm : ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → y.val.support ∉ (Σₑ) →
      r.BoundaryMeridians h T.B y)
    (hb : ∀ d ≤ r.graphP₀ h n, ∀ y ∈ T.mixedTestPoints hd, (ℛ d).toMod.VBAt y)
    (hs : ∀ d ≤ r.graphP₀ h n, 1 < finrank ℂ ((ℛ d).valueSpace x) →
      ∀ y, lineSpan (ℛ d).toMod y = ⊤) :
    MarkedOrderSatDet (h := h) (T := T) (n := n) := by
  exact Q.ordinary_at_marked_order_mixed x hm
    (fun d hle y hy ↦ hb d hle y ((Twisted.mem_mixedTestPoints hd y).mpr hy)) hs

end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
