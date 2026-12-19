import GenusRealOrder40
import GenusRealSheet40

/-! # A deep sheet at a prescribed tensor weight, with real exponents -/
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
section
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
local notation "Σₑ" => mixedEdge Δ (Set.range T.B.w.hom)ᶜ

/-- Separate the boundary tests from the descent. The only points requiring
an additional local freeness test are on the mixed locus. -/
def MixedBlocks : Prop :=
    (∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → y.val.support ∉ (Σₑ) →
      r.BoundaryMeridians h T.B y) ∧
    (∀ d ≤ r.graphP₀ h n, ∀ y : T.B.Z.ratPt, y.val.support ∈ (Σₑ) → (ℛ d).toMod.VBAt y) ∧
    (∃ x : 𝓟, ∀ d ≤ r.graphP₀ h n, 1 < finrank ℂ ((ℛ d).valueSpace x) →
      ∀ y, lineSpan (ℛ d).toMod y = ⊤)

/-- A single prolongation in the chosen even degree is enough, not a
logarithmic gauge in all degrees. -/
theorem rounded_order_mixed (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) (ht : ∃ N, r.MarkedTop h W T.B n N)
    (hb : MixedBlocks (h := h) (T := T) (n := n)) :
    RoundedOrder (h := h) (T := T) (n := n) := by
  obtain ⟨N,hm⟩ := ht
  obtain ⟨hu,hv,x,hx⟩ := hb
  refine rounded_order (T := T) hn hl ha (r.gradeReading_of_markedTop h W T.B hm he) x ?_ hx
  intro d hd y hy
  by_cases hz : y.val.support ∈ (Σₑ)
  · exact hv d hd y hz
  exact r.degreeReadings_vbAt_outside_mixed h W T.B n (d : ℤ) y hz (fun _ ↦ hu y hy hz)

/-- A slope budget for the *actual* last saturation. Quantification only
concerns descended adjacent logarithmic arrows and maps detecting the true
order. This is a separate positivity hypothesis, not an existence claim. -/
def TerminalSlope : Prop :=
    ∀ (m : ℕ) (_ : r.graphP₀ h n = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg) (hi : i ≠ 0),
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) →
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let C := Chain.ofGrading B
      (∀ a, C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) →
      ∀ (hlen : C.p₀ ≤ l) (hv : (C.piece C.p₀).VB),
        ∃ b d : ℕ, b < T.lastRank B i hi hlen hv * d ∧
          Approximable (T.B.twist D l ^ b / T.lastSatDet B i hi hlen hv ^ d)

/-- Retain the actual tensor cover; strict slope, not necessarily a
nonpositive determinant, suffices. -/
theorem RoundedOrder.of_slope (ho : RoundedOrder (h := h) (T := T) (n := n))
    (hp : TerminalSlope (h := h) (T := T) (n := n)) :
    Big (canonical T.B.Z.π) ∧ r.HasSheet := by
  obtain ⟨m,hm,A,f,N,j,u,hi,_,_,_,_,hf,_,_,_,_,hl,_,hw,_,_,_,_,hv,_⟩ := ho
  obtain ⟨b,d,hs,hb⟩ := hp m hm A f (u.comp j) hi hf hw hl hv
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  have hbig := T.big_of_sat_det_slope B (u.comp j) hi hl hv hs hb
  exact ⟨hbig,T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
    T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,hbig⟩
end

/-- Choose the degree and the downstairs line before the quotient, which
can refine any prescribed finite image. No balanced power, prescribed
realization, or algebraic terminal order is part of the input. -/
theorem real_sheet_at_least (hg : BaseEstimate h W) (cutoff : ℕ) :
    ∃ (n : ℕ) (D : W.T.X.Line), cutoff ≤ n ∧ 0 < n ∧ Even n ∧ BasePower h W n D ∧
      Big (D / boundaryLine W.edge) ∧ ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W D (r.graphTensorWeight h n), T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
          ((r.griffithsLogGauge h T.B ∨ ∃ N, r.MarkedTop h W T.B n N) →
          MixedBlocks (h := h) (T := T) (n := n) →
          RoundedOrder (h := h) (T := T) (n := n) ∧
          (TerminalSlope (h := h) (T := T) (n := n) → Big (canonical T.B.Z.π) ∧ r.HasSheet)) := by
  obtain ⟨q,hq⟩ := eventually_atTop.mp (r.rounded_tail h W hg)
  let n := 2 * (cutoff + q)
  have he : Even n := even_iff_exists_two_mul.mpr ⟨_,rfl⟩
  obtain ⟨D,hn,hD,hbig,ht⟩ := hq n (by dsimp [n]; omega) he
  refine ⟨n,D,by dsimp [n]; omega,hn,he,hD,hbig,fun start ↦ ?_⟩
  obtain ⟨T,h1,hk,hf⟩ := ht start
  refine ⟨T,h1,hk,fun ht' hb ↦ ?_⟩
  have hm : ∃ N, r.MarkedTop h W T.B n N := by
    rcases ht' with hx | hx
    · obtain ⟨N,hN,-⟩ := hf hx
      exact ⟨N,hN.marked⟩
    exact hx
  have ho := rounded_order_mixed (T := T) hn he (r.graphP₀_le_weight h n)
    (upper_of_power h W hD) hm hb
  exact ⟨ho,ho.of_slope⟩

#print axioms rounded_order_mixed
#print axioms RoundedOrder.of_slope
#print axioms real_sheet_at_least
end SelectedFrame.Restriction
end Positive.Active
end
