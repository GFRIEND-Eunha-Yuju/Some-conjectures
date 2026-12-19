import DengGraphOrdinary
import DengRankRestriction

/-! # The determinant metric of the saturated terminal tensor image

We use the off-divisor Hodge norm of the actual filtered readings. In
particular no generation assertion about the kernel is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module Filter Topology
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
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.FilteredReadings
open SatSingular GramTransition GramImage OpenRank
variable {Y : SchFT ℂ} {D : Set Y.X} {ι E H : Type}
    [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : FilteredReadings D Set.univ ι E H)

/-- Read a germ in the Hodge metric, not in the storage norm. -/
def hodgeRead : Readout C.toMod (fun _ : Off D ↦ H) :=
  fun p ↦ (C.metric ⟨p,trivial⟩).comp (C.offLinear ⟨p,trivial⟩)

theorem hodgeRead_slow (y : Y.ratPt) (a : Equation D y) (s : C.toMod.Raw)
    (hs : C.toMod.RegAt y s) :
    Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖C.hodgeRead p (s p.val)‖) := by
  obtain ⟨v,hv⟩ := C.regAt_iff.mp hs
  obtain ⟨w,hw,he⟩ := (s y).property
  have hv' : C.Weight v y := hw.congr (Germ.coe_eq.mp (he.trans hv.self_of_nhds.symm))
  apply (Slow.off_restrict_iff a (univ_mem : Set.univ ∈ 𝓝 y) _).mpr
  apply (hv'.2.self_of_nhds a).mono
  filter_upwards [((punct_nhds D y).comp (punctOn_val D y Set.univ)).eventually hv] with p hp
  change ‖C.metric p (C.offValue p (s p.val.val))‖ ≤ _
  exact le_of_eq (congrArg (fun z ↦ ‖C.metric p z‖) (C.offValue_rep p hp))

/-- Fixed-centre coordinates suffice for faithfulness on the ordinary fibre.
No centre on the boundary is asked to have such a basis. -/
theorem hodgeRead_detects (hd : IsClosed D) (x : Off D)
    (hi : Function.Injective (C.metric ⟨x,trivial⟩))
    (hl : ∀ s, C.LiftAt s ⟨x,trivial⟩ → ∃ M : ℝ, ∀ᶠ q in 𝓝 (⟨x,trivial⟩ : OffOn D Set.univ),
      ‖C.metric q (s q)‖ ≤ M)
    {d : ℕ} (A : OffOn D Set.univ → E →ₗ[ℂ] (Fin d → ℂ))
    (L : OffOn D Set.univ → (Fin d → ℂ) →ₗ[ℂ] E)
    (hc : ∀ᶠ q in 𝓝 (⟨x,trivial⟩ : OffOn D Set.univ),
        (∀ v, A q (L q v) = v) ∧
        (∀ z ∈ C.valueSpace q, L q (A q z) = z) ∧
        LinearMap.range (L q) = C.valueSpace q ∧
        (∀ s : OffOn D Set.univ → E, C.LiftAt s q ↔
          (∀ᶠ u in 𝓝 q, s u ∈ C.valueSpace u) ∧ ∀ i, HolAt (fun u ↦ A u (s u) i) q) ∧
        (∀ t : OffOn D Set.univ → Fin d → ℂ,
          C.LiftAt (fun u ↦ L u (t u)) q ↔ ∀ i, HolAt (fun u ↦ t u i) q)) :
    Detects (C.hodgeRead x) := by
  let p : OffOn D Set.univ := ⟨x,trivial⟩
  let b := Pi.basisFun ℂ (Fin d)
  let v := fun i q ↦ L q (b i)
  have hv (i) : C.Weight (v i) p.val.val := by
    have ht : ∀ᶠ q in 𝓝 p, C.LiftAt (v i) q := by
      filter_upwards [hc] with q hq
      exact (hq.2.2.2.2 (fun _ ↦ b i)).mpr (fun _ ↦ regAt_const)
    exact weight_of_bounded_off hd ht (hl _ ht.self_of_nhds)
  have hlin : ∀ᶠ q in 𝓝 p, LinearIndependent ℂ (fun i ↦ v i q) := by
    filter_upwards [hc] with q hq
    exact b.linearIndependent.map' (L q) (LinearMap.ker_eq_bot.mpr
      (Function.LeftInverse.injective (f := L q) (g := A q) hq.1))
  have hex (s) (hs : C.Weight s p.val.val) : ∃ t : Fin d → OffOn D Set.univ → ℂ,
      (∀ i, HolAt (t i) p) ∧ ∀ᶠ q in 𝓝 p, ∑ i, t i q • v i q = s q := by
    have ht := hs.1
    rw [punctOn_eq_nhds_off] at ht
    refine ⟨fun i q ↦ b.coord i (A q (s q)), ?_, ?_⟩
    · intro i
      simpa only [b,Module.Basis.coord_apply,Pi.basisFun_repr] using
        ((hc.self_of_nhds.2.2.2.1 s).mp ht.self_of_nhds).2 i
    filter_upwards [hc,ht] with q hq hq'
    have he := congrArg (L q) (b.sum_repr (A q (s q)))
    rw [map_sum] at he
    simpa only [v,Module.Basis.coord_apply,map_smul] using he.trans (hq.2.1 _ hq'.mem_valueSpace)
  obtain ⟨e,he⟩ := basis_of_expansion hd univ_mem hv hlin hex
  apply detects_of_basis _ e
  have heq (i : Fin d) : C.hodgeRead x (e i) = C.metric p (v i p) := by
    change C.metric p (C.offValue p (e i)) = _
    rw [he, C.offValue_rep p (C.sectionOf_val (hv i)).symm]
  change LinearIndependent ℂ (fun i ↦ C.hodgeRead x (e i))
  rw [funext heq]
  exact hlin.self_of_nhds.map' (C.metric p) (LinearMap.ker_eq_bot.mpr hi)

#print axioms hodgeRead_slow
#print axioms hodgeRead_detects
end Positive.Active.Deng.FilteredReadings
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
open Deng.SatSingular GramTransition GramImage OpenRank
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower
variable {Y A₀ : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A₀ ⟶ P.O} {m : ℕ} (B : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)

/-- For the graph tensor this requires no additional hypotheses, at any degree. -/
theorem degreeReadings_hodge_detects (n : ℕ) (k : ℤ) (p : Off B.boundary.divisor) :
    Detects ((r.degreeReadings h B n k Set.univ).hodgeRead p) := by
  let q : OffOn B.boundary.divisor Set.univ := ⟨p,trivial⟩
  obtain ⟨_,a,c,hc⟩ := r.degreeReadings_chart h B n k q
  refine FilteredReadings.hodgeRead_detects _ B.active_snc.isClosed p ?_
    (fun _ hs ↦ r.degreeReadings_metric_bounded h B n k q hs) a c hc
  exact (tensorHodgeCoords _ _).injective

#print axioms degreeReadings_hodge_detects
end Adjacent

section Saturated
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000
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

/-- Ordinary tangent contractions of the outgoing kernel vanish, even if the
terminal index is zero, where the chain has inserted a zero arrow. -/
theorem graph_outgoing_read_zero (j : Fin (m+2)) (p : 𝓟)
    (v : (ℛ j.val).toMod p.val.val)
    (hv : outgoing (𝒜) (δ) j p.val.val v = 0) (a : Tg p.val.val) :
    (H₀) p a ((ℛ j.val).offValue p v) = 0 := by
  induction j using Fin.cases with
  | zero =>
    have ht := r.readingHiggs_prod_zero h T.B n (k := ((0 : Fin (m+2)).val : ℤ)) (p := p)
      ((ℛ (0 : Fin (m+2)).val).offValue_mem p v) [a] (by simp)
    simp only [List.map_singleton,List.prod_singleton] at ht
    exact ht
  | succ j =>
    have ha := adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j
    change (ha.toLocalArrow T.B.active_snc).glue p.val.val v = 0 at hv
    rw [← ha.glue_value T.B.active_snc p v a,hv,map_zero]

#print axioms graph_outgoing_read_zero
end Saturated
end SelectedFrame.Restriction
end Positive.Active
end
