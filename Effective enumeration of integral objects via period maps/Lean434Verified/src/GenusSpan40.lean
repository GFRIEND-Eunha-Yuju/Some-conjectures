import GenusMixedOrder40
import DengVBHigher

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

/-- An interval of failures can receive no propagation from its neighbours.
There is no rank condition at either endpoint of the full grading. -/
private theorem spanByIntervals (N : ℕ) (large P U Dn : ℕ → Prop)
    (small : ∀ d ≤ N, ¬ large d → P d)
    (rise : ∀ d < N, U d → P d → P (d+1))
    (fall : ∀ d < N, Dn d → P (d+1) → P d)
    (seed : ∀ a b : ℕ, a ≤ b → b ≤ N → (∀ i, a ≤ i → i ≤ b → large i) →
      (∀ j, j+1 = a → ¬ U j) → (b < N → ¬ Dn b) → ∃ i, a ≤ i ∧ i ≤ b ∧ P i) :
    ∀ d ≤ N, P d := by
  classical
  intro d hd
  by_contra hbad
  obtain ⟨a,ha,hmin⟩ := wellFounded_lt.has_min {i : ℕ | i ≤ N ∧ ¬ P i} ⟨d,hd,hbad⟩
  change a ≤ N ∧ ¬ P a at ha
  have left (j : ℕ) (e : j+1 = a) (u : U j) : False := by
    have hj : P j := by
      by_contra h
      exact hmin j ⟨by omega,h⟩ (by omega)
    exact ha.2 (e ▸ rise j (by omega) u hj)
  have run (b : ℕ) (hab : a ≤ b) (hb : b ≤ N) : ∀ i, a ≤ i → i ≤ b → ¬ P i := by
    induction b, hab using Nat.le_induction with
    | base =>
      intro i hi hi'
      exact (le_antisymm hi' hi).symm ▸ ha.2
    | succ b hab ih =>
      have prev := ih (by omega)
      intro i lo hi
      by_cases hle : i ≤ b
      · exact prev i lo hle
      have eq : i = b+1 := by omega
      subst i
      intro hp
      obtain ⟨k,hk,hk',hs⟩ := seed a b hab (by omega)
        (fun j hj hj' ↦ by_contra fun h ↦ prev j hj hj' (small j (by omega) h)) left
        (fun lt dn ↦ prev b hab le_rfl (fall b lt dn hp))
      exact prev k hk hk' hs
  have bad := run N ha.1 le_rfl
  obtain ⟨k,hk,hk',hs⟩ := seed a N ha.1 le_rfl
    (fun j hj hj' ↦ by_contra fun h ↦ bad j hj hj' (small j hj' h)) left
    (fun lt ↦ (lt_irrefl N lt).elim)
  exact bad k hk hk' hs

/-- The actual glued degree-(d+1) to degree-d arrow, before algebraization. -/
def degreeLogArrow (d : ℕ) :
    (ℛ (d+1)).toMod.Hom ((ℛ d).toMod.tensor ((φ).pullMod (𝒦))) :=
  ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) (Fin.last d)).toLocalArrow
    T.B.active_snc).glue

local notation "θ" i => degreeLogArrow (r := r) (h := h) (T := T) (n := n) i
local notation "κ₀" => logCotangent_vb T.B.active_snc

/-- Only intervals of large grades with neither incoming rank test need
an independent seed. One generated degree anywhere in each suffices. -/
theorem degreeReadings_span_of_blocked_intervals (x : 𝓟)
    (hm : ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → y.val.support ∉ (Σₑ) →
      r.BoundaryMeridians h T.B y)
    (hb : ∀ d ≤ r.graphP₀ h n, ∀ y : T.B.Z.ratPt, y.val.support ∈ (Σₑ) → (ℛ d).toMod.VBAt y)
    (seed : ∀ a c : ℕ, a ≤ c → c ≤ r.graphP₀ h n →
      (∀ i, a ≤ i → i ≤ c → 1 < finrank ℂ ((ℛ i).valueSpace x)) →
      (∀ j, j+1 = a → ¬ (∀ y, FibreMinor (θ j) y)) →
      (c < r.graphP₀ h n → ¬ (∀ y, FibreOnto (contract (κ₀) (θ c)) y)) →
      ∃ i, a ≤ i ∧ i ≤ c ∧ ∀ y, lineSpan (ℛ i).toMod y = ⊤) :
    ∀ d ≤ r.graphP₀ h n, ∀ y, lineSpan (ℛ d).toMod y = ⊤ := by
  have hv (d : ℕ) (hd : d ≤ r.graphP₀ h n) : (ℛ d).toMod.VB := by
    intro y
    by_cases hz : y.val.support ∈ (Σₑ)
    · exact hb d hd y hz
    exact r.degreeReadings_vbAt_outside_mixed h W T.B n (d : ℤ) y hz (fun hy ↦ hm y hy hz)
  refine spanByIntervals (r.graphP₀ h n) (fun i ↦ 1 < finrank ℂ ((ℛ i).valueSpace x))
    (fun i ↦ ∀ y, lineSpan (ℛ i).toMod y = ⊤) (fun j ↦ ∀ y, FibreMinor (θ j) y)
    (fun j ↦ ∀ y, FibreOnto (contract (κ₀) (θ j)) y) ?_ ?_ ?_ seed
  · intro d hd hs
    obtain ⟨A⟩ := (r.degreeReadings_model_iff h W T.B n (d : ℤ) x).mpr
      ⟨fun y _ ↦ hv d hd y, fun hbig ↦ (hs hbig).elim⟩
    exact analytic_span A.vb.fp A.bc
  · intro d hd
    exact up (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le)
  · intro d hd
    exact down (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le)

/-- A purely residue-rank criterion in arbitrary dimension: no `lineSpan`
input, including at the highest degree. -/
theorem GraphDeepChoice.ordinary_at_marked_order_rank_cuts (Q : r.GraphDeepChoice h W n start T)
    (x : 𝓟)
    (hm : ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → y.val.support ∉ (Σₑ) →
      r.BoundaryMeridians h T.B y)
    (hb : ∀ d ≤ r.graphP₀ h n, ∀ y : T.B.Z.ratPt, y.val.support ∈ (Σₑ) → (ℛ d).toMod.VBAt y)
    (cuts : ∀ a c : ℕ, a ≤ c → c ≤ r.graphP₀ h n →
      (∀ i, a ≤ i → i ≤ c → 1 < finrank ℂ ((ℛ i).valueSpace x)) →
      (∃ j, j+1 = a ∧ ∀ y, FibreMinor (θ j) y) ∨
      (c < r.graphP₀ h n ∧ ∀ y, FibreOnto (contract (κ₀) (θ c)) y)) :
    MarkedOrderSatDet (h := h) (T := T) (n := n) := by
  apply Q.ordinary_at_marked_order_mixed x hm hb
  have hs := degreeReadings_span_of_blocked_intervals (r := r) (h := h) (T := T) (n := n)
    x hm hb (by
      intro a c hac hc hi left right
      rcases cuts a c hac hc hi with ⟨j,e,u⟩ | ⟨lt,dn⟩
      · exact (left j e u).elim
      · exact (right lt dn).elim)
  exact fun d hd _ ↦ hs d hd

#print axioms degreeReadings_span_of_blocked_intervals
#print axioms GraphDeepChoice.ordinary_at_marked_order_rank_cuts
end Adjacent
end SelectedFrame.Restriction
end Positive.Active
