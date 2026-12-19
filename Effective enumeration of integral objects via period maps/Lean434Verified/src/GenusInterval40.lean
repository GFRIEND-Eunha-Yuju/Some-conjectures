import GenusDeep40
import GenusFreeCross40
import GenusSpan40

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
open ImmersedPolarized Q478.Twelve.PolarizedDifferential
local notation "Ξ" => (Set.range T.B.w.hom)ᶜ
local notation "Σₑ" => mixedEdge Δ Ξ
open Positive.Active.SelectedFrame.SectionModel.VBHigher
local notation "θ" i => degreeLogArrow (r := r) (h := h) (T := T) (n := n) i
local notation "κ₀" => logCotangent_vb T.B.active_snc

/-! # Obstructions at arbitrary spectrum, without a meridian condition

Only occupied degrees are tested for freeness. If all are free, a failure
of algebraization forces a whole interval of failed spans, bounded by actual
residue failures at points (or endpoints). No assumption on the size of the
ambient local system or on the eigenvalues of inertia occurs here. -/
open private spanByIntervals from GenusSpan40

/-- The reading block has positive rank at *every* interior point. The
meridian exclusion is a consequence of failure, never an input. -/
def OccupiedDefect : Prop :=
    ∃ d ≤ r.graphP₀ h n, (∀ x : 𝓟, 0 < finrank ℂ ((ℛ d).valueSpace x)) ∧
      ∃ y : T.B.Z.ratPt, y.val.support ∈ Δ ∧ ¬ (ℛ d).toMod.VBAt y ∧
        ((y.val.support ∈ (Σₑ) ∧ 1 < Order.coheight y.val.support) ∨
         (y.val.support ∉ (Σₑ) ∧ ¬ r.BoundaryMeridians h T.B y))

/-- Point witnesses are required only for the inward rank tests at the
ends of the interval. The obstruction to generation is exhibited in every
intermediate degree; the ranks do not depend on the chosen evaluation point. -/
def IntervalDefect : Prop :=
    ∃ a c : ℕ, a ≤ c ∧ c ≤ r.graphP₀ h n ∧
      (∀ i, a ≤ i → i ≤ c → (∀ x : 𝓟, 1 < finrank ℂ ((ℛ i).valueSpace x)) ∧
        ∃ y, lineSpan (ℛ i).toMod y ≠ ⊤) ∧
      (∀ j, j+1 = a → ∃ y, ¬ FibreMinor (θ j) y) ∧
      (c < r.graphP₀ h n → ∃ y, ¬ FibreOnto (contract (κ₀) (θ c)) y)

theorem free_of_no_occupied_defect (h₀ : ¬ OccupiedDefect (h := h) (T := T) (n := n))
    (d : ℕ) (hd : d ≤ r.graphP₀ h n) : (ℛ d).toMod.VB := by
  intro y
  by_cases hy : y.val.support ∈ Δ
  · by_contra fail
    apply h₀
    refine ⟨d,hd,fun x ↦ ?_,y,hy,fail,?_⟩
    · exact Nat.pos_of_ne_zero fun e ↦ fail
        (r.degreeReadings_freeAt_rank_zero h T.B y n (d : ℤ) x e).vbAt
    by_cases hz : y.val.support ∈ (Σₑ)
    · exact Or.inl ⟨hz,(mixedEdge_sheet W T.B).2.1 _ hz⟩
    exact Or.inr ⟨hz,fun hu ↦ fail (r.degreeReadings_vbAt_outside_mixed h W T.B n
      (d : ℤ) y hz (fun _ ↦ hu))⟩
  obtain ⟨_,ha⟩ := r.degreeReadings_freeAt_off h T.B n (d : ℤ) y hy
  exact ha.vbAt

theorem span_of_no_interval_defect (hv : ∀ d ≤ r.graphP₀ h n, (ℛ d).toMod.VB)
    (h₁ : ¬ IntervalDefect (h := h) (T := T) (n := n)) :
    ∀ d ≤ r.graphP₀ h n, ∀ y, lineSpan (ℛ d).toMod y = ⊤ := by
  classical
  refine spanByIntervals (r.graphP₀ h n) (fun i ↦ ∀ x : 𝓟, 1 < finrank ℂ ((ℛ i).valueSpace x))
    (fun i ↦ ∀ y, lineSpan (ℛ i).toMod y = ⊤) (fun j ↦ ∀ y, FibreMinor (θ j) y)
    (fun j ↦ ∀ y, FibreOnto (contract (κ₀) (θ j)) y) ?_ ?_ ?_ ?_
  · intro d hd hs
    obtain ⟨x,hx⟩ := not_forall.mp hs
    obtain ⟨A⟩ := (r.degreeReadings_model_iff h W T.B n (d : ℤ) x).mpr
      ⟨fun y _ ↦ hv d hd y, fun hbig ↦ (hx hbig).elim⟩
    exact analytic_span A.vb.fp A.bc
  · intro d hd
    exact up (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le)
  · intro d hd
    exact down (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le)
  · intro a c hac hc hr hu hd
    by_contra hn
    exact h₁ ⟨a,c,hac,hc,fun i hi hi' ↦ ⟨hr i hi hi',not_forall.mp (fun h ↦ hn ⟨i,hi,hi',h⟩)⟩,
      fun j hj ↦ not_forall.mp (hu j hj),fun hj ↦ not_forall.mp (hd hj)⟩

/-- This characterization includes the zero sheaves, not just the strata
with nonempty words. -/
theorem simultaneous_models_iff :
    (∀ d ≤ r.graphP₀ h n, Nonempty (Realization (ℛ d).toMod)) ↔
      ¬ OccupiedDefect (h := h) (T := T) (n := n) ∧
      ¬ IntervalDefect (h := h) (T := T) (n := n) := by
  constructor
  · intro hm
    constructor
    · rintro ⟨d,hd,_,y,hmem,hy,_⟩
      obtain ⟨A⟩ := hm d hd
      obtain ⟨p⟩ := exists_off T.B.active_snc
      exact hy (((r.degreeReadings_model_iff h W T.B n (d : ℤ) ⟨p,trivial⟩).mp ⟨A⟩).1 y hmem)
    · rintro ⟨a,c,ha,hc,hi,_⟩
      obtain ⟨A⟩ := hm a (ha.trans hc)
      obtain ⟨y,hy⟩ := (hi a le_rfl ha).2
      exact hy (analytic_span A.vb.fp A.bc y)
  · rintro ⟨h₀,h₁⟩ d hd
    have hv := free_of_no_occupied_defect h₀
    obtain ⟨p⟩ := exists_off T.B.active_snc
    exact (r.degreeReadings_model_iff h W T.B n (d : ℤ) ⟨p,trivial⟩).mpr
      ⟨fun y _ ↦ hv d hd y, fun _ ↦ span_of_no_interval_defect hv h₁ d hd⟩

#print axioms free_of_no_occupied_defect
#print axioms span_of_no_interval_defect
#print axioms simultaneous_models_iff
end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
