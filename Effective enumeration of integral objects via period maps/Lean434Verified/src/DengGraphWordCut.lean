import DengGraphWordMark
import DengSingleSlope
import WholeArcWindow

/-! # The actual last order and the boundary-cleared ordinary tensor

On a fixed sheet, comparison of the zero loci at all orders identifies the
unique maximal nonzero order, independently of the model. The kernel here
is the kernel of every directional operator, not the zero set of a single
diagonal evaluation. The tensor is obtained before any positivity test.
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
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {start : FiniteImage (F.C.loopGroup r.b)}
    {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
open ImmersedPolarized Q478.Twelve.PolarizedDifferential
local notation "H₀" => r.readingHiggs h T.B n
local notation "C∞" => r.gradeReadings h T.B n Set.univ
local notation "Ω" => Off Δ
open Deng.FilteredReadings.Coframe
open PolyDisc Metric LocalFrames

/-- In particular this statement compares two independently chosen realizations:
the right hand side is intrinsic, even if the auxiliary bundles are different. -/
theorem last_order_iff_marked {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Chain (𝒦) U) (i : (Λ).toMod.Hom U) (hi : i ≠ 0)
    (hz : ∀ k, C.κ i k = 0 ↔ ∀ x : 𝓟, r.markedSpan h T.B n k x = ⊥) (k : ℕ) :
    C.lastOrder i hi = k ↔
      (∃ x : 𝓟, r.markedSpan h T.B n k x ≠ ⊥) ∧
      (∀ (x : 𝓟) (u : Tg x.val.val), r.markedSpan h T.B n k x ≤ LinearMap.ker ((H₀) x u)) ∧
      (∀ j, k < j → ∀ x : 𝓟, r.markedSpan h T.B n j x = ⊥) := by
  have hk := C.lastOrder_last i hi
  constructor
  · rintro rfl
    have halt (j) (hj : C.lastOrder i hi < j) := (hz j).mp (hk.2.2 j hj)
    refine ⟨not_forall.mp (mt (hz _).mpr hk.2.1),?_,halt⟩
    intro x u v hv
    have hmem : (H₀) x u v ∈ r.markedSpan h T.B n (C.lastOrder i hi + 1) x :=
      r.markedSpan_succ h T.B n _ x u hv
    rw [halt _ (Nat.lt_succ_self _) x, Submodule.mem_bot] at hmem
    exact hmem
  · rintro ⟨⟨x,hx⟩,-,hend⟩
    exact le_antisymm (le_of_not_gt fun hlt ↦ hk.2.1 ((hz _).mpr (hend _ hlt)))
      (le_of_not_gt fun hlt ↦ hx ((hz _).mp (hk.2.2 _ hlt) x))

/-- Produce the ordinary tensor at that order and reduce the terminal test
on this exact sheet to one kernel, with no uniformity in the order. -/
theorem cleared_and_terminal {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (𝒦) U) (i : (Λ).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB) :
    let E := Chain.ofGrading C
    let k := E.lastOrder i hi
    (∃ u, E.Cleared i T.B.active_snc l k u) ∧
      (T.B.kernelSpans C hb k → ∀ j : ProjectiveEmbedding T.B.Z.π,
        (⟨r,W,D,T,j⟩ : F.SectionModel l).Terminal) := by
  let E := Chain.ofGrading C
  have hk := E.lastOrder_last i hi
  refine ⟨hk.clear (sncn_of_dim T.B.active_snc) (grading_piece_vb C hb _ hk.1)
    (hk.1.trans hlen),?_⟩
  intro hgen j
  refine ⟨U,C,i,hi,hlen,hb,?_⟩
  intro a ha
  exact (ha.unique hk).symm ▸ hgen
end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
