import DengLogWord
import DengGraphIndexPositive

/-! # Comparing a saturated algebraic marking with the actual period readings

The algebraic stalk element `1` gives the distinguished complex vector up to
the nowhere-zero scalar of the marking. We prove this using a regular frame;
the raw family of ones need not be a section of the compact analytic line.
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

section UnitFrame
variable {Y : SchFT ℂ} {D' : Set Y.X} {U : Set Y.ratPt}
    {ι E H' : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H'] [NormedSpace ℂ H']
    (C : FilteredReadings D' U ι E H') {N : Y.X.Line}
local notation "ψ" => Y.π.anHolMap cxPt
private theorem unit_frame (A : Realization C.toMod) (i : N.toMod.Hom A.alg)
    (p : OffOn D' U) (g : ℂ) (z : E)
    (hm : ∀ t : (HolSheaf Y.ratPt).Raw, (Y.holLine cxPt N).RegAt p.val.val t →
      C.offLinear p ((((ψ).isBC_mapLine N).baseChange A.u i) p.val.val (t p.val.val)) =
        (g * vals t p.val.val) • z) :
    C.offLinear p (A.u p.val.val (i p.val.val.val.support
      (1 : Y.X.𝒪 p.val.val.val.support))) = g • z := by
  let J := ((ψ).isBC_mapLine N).baseChange A.u i
  have e := ((ψ).isBC_mapLine N).baseChange_apply A.u i p.val.val (1 : Y.X.Os p.val.val.val.support)
  change J p.val.val (ψ p.val.val 1) = _ at e
  rw [map_one] at e
  obtain ⟨v,hv⟩ := (Y.holLine cxPt N).exists_frame p.val.val
  have he := hm v.val hv
  have hu : v.val p.val.val = (v.val p.val.val) • (1 : (HolSheaf Y.ratPt) p.val.val) := (mul_one _).symm
  rw [hu,map_smul,map_smulₛₗ] at he
  change (vals v.val p.val.val) • C.offLinear p (J p.val.val (1 : (HolSheaf Y.ratPt) p.val.val)) =
    (g * vals v.val p.val.val) • z at he
  rw [mul_comm, ← smul_smul] at he
  exact (congrArg (C.offLinear p) e.symm).trans (smul_right_injective E (vals_ne v p.val.val) he)
end UnitFrame

private theorem marked_one (A : Realization (C∞).toMod) (i : (Λ).toMod.Hom A.alg)
    (g : Ω → ℂ) (hm : r.gradeSheafMarked h T.B n (Λ) g (((φ).isBC_mapLine (Λ)).baseChange A.u i))
    (p : 𝓟) : (C∞).offLinear p (A.u p.val.val (i p.val.val.val.support
      (1 : T.B.Z.X.𝒪 p.val.val.val.support))) = g p.val • r.gradeReading h T.B n Set.univ 1 p := by
  refine unit_frame (C∞) A i p (g p.val) (r.gradeReading h T.B n Set.univ 1 p) ?_
  intro t ht
  exact (C∞).offValue_rep p (hm _ _ ht).symm

/-- Choose the saturated inclusion in the prescribed block without forgetting
its comparison with the distinguished vector in the actual period frames. -/
theorem GraphDeepChoice.marked_initial (Q : r.GraphDeepChoice h W n start T)
    (hm : r.graphP₀ h n = m) (A : Realization (ℛ m).toMod) :
    ∃ (i : (Λ).toMod.Hom A.alg) (g : Ω → ℂ), i ≠ 0 ∧ (∀ y, Function.Injective (i y)) ∧
      i.range = saturation i ∧ (∀ y, Module.IsTorsionFree (T.B.Z.X.𝒪 y) (i.range.quotient y)) ∧
      (∀ y, g y ≠ 0) ∧ r.GradeMarking h W T.B n (Λ) g ∧
      ∀ p : 𝓟, (ℛ m).offLinear p (A.u p.val.val (i p.val.val.val.support
        (1 : T.B.Z.X.𝒪 p.val.val.val.support))) = g p.val • r.gradeReading h T.B n Set.univ 1 p := by
  subst m
  obtain ⟨g,hn,hm,i,⟨hi,ha,_,hin,hs,ht⟩,-⟩ := Q.embedded.saturated r h W T.B A.vb A.bc
  exact ⟨i,g,hi,hin,hs,ht,hn,hm,marked_one A i g ha⟩

/-- Uniform pointwise test, including the order zero. -/
theorem markedSpan_eq_bot_iff (k : ℕ) (x : 𝓟) :
    r.markedSpan h T.B n k x = ⊥ ↔ ∀ s : List (Tg x.val.val), s.length = k →
      r.markedIterate h T.B n x s = 0 := by
  constructor
  · intro hzero s hs
    have hm : r.markedIterate h T.B n x s ∈ r.markedSpan h T.B n k x :=
      Submodule.subset_span ⟨s,hs,rfl⟩
    rwa [hzero, Submodule.mem_bot] at hm
  intro hz
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro z ⟨s,hs,rfl⟩
  exact (Submodule.mem_bot ℂ).mpr (hz s hs)
end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
