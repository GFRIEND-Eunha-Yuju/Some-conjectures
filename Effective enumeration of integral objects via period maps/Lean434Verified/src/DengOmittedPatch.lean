import DengOmittedClass
import DengGradeLog

/-! # Vanishing with the actual local equation, on a punctured neighbourhood

Here the upper-step coordinates have already been controlled uniformly
modulo the next filtration term.  We only differentiate the analytic lifts of
the source frame in the base coordinates. -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096
open Deng.BlockRead

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

theorem omitted_transition (i : Fin I.n) (hi : (I.ι i).val ∉ D.boundary.selected) :
    I.m.transition (i.castAdd I.C.dim) = 1 := by
  by_contra hn
  exact hi ((r.crossing_weight_or_log h a D I.ι I.C I.m i).mpr
    ((nontrivial_iff I.m.commute I.m.character_unit _).mp hn))

omit [IsOpenImmersion j.hom] in
theorem hol_point_center : HolAt I.point (I.t x) := by
  apply (crossing_coord D I.ι I.C).2.2.1
  rw [show I.t x = 0 from (crossing_coord D I.ι I.C).1]
  intro i; simpa using I.C.pos
end GeneralChart

namespace ChartLift
variable {r h D} {x : D.Z.ratPt} {p : ℤ} {b₁ l b₂ l₂ : ℕ}
    (C : r.ChartLift h D x p b₁ l) (C' : r.ChartLift h D x (p-1) b₂ l₂)

theorem derivative_bound {δ : ℝ} (hle : δ ≤ (I₀ x).C.radius) (hf : C.Fits δ)
    (j : Fin l) (i : Fin ((I₀ x).n + (I₀ x).C.dim)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x,
      ‖fderiv ℂ ((C.quotient hle hf).v j) ((I₀ x).t y) (Pi.single i 1)‖ ≤ B := by
  let I := I₀ x
  have he : I.point (I.t x) = x := I.point_coord I.C.mem_patch
  have hv : HolAt (C.vec j) (I.point (I.t x)) := by rw [he]; exact C.vec_hol j C.mem I.C.mem_patch
  have ha : AnalyticAt ℂ ((C.quotient hle hf).v j) (I.t x) :=
    (hv.comp I.hol_point_center).analyticAt
  have ht : ContinuousAt I.t x := ((crossing_coord D I.ι I.C).2.1 I.C.mem_patch).continuousAt
  have hc := (ha.fderiv.continuousAt.comp ht).clm_apply
    (continuousAt_const (y := (Pi.single i 1 : Cn (I.n + I.C.dim))))
  exact ⟨_,add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,
    (hc.norm.tendsto.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩

namespace Logged
variable {C C'} (N : C.Logged C')

theorem coeff_estimate (j : Fin l) (u : Fin l₂) (i : Fin ((I₀ x).n + (I₀ x).C.dim))
    (hn : i ∈ normalAxes (I₀ x).n (I₀ x).C.dim) (hi : (I₀ x).m.transition i = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in punct Δ x,
      logFrameCoords N.data.w q.val i ≠ 0 ∧
      ‖N.chart.coeff (𝒜).snc j u i q.val‖ ≤ K * ‖logFrameCoords N.data.w q.val i‖ := by
  obtain ⟨B,hB,hc⟩ := N.T.right
  obtain ⟨M,hM,hd⟩ := C.derivative_bound N.T.le N.T.fits j i
  refine ⟨B*M,mul_pos hB hM,?_⟩
  filter_upwards [(punct_nhds Δ x).eventually (N.T.op.eventually_mem N.T.mem),
    (punct_nhds Δ x).eventually hd] with q hq hdq
  let v : OffOn Δ N.T.U := ⟨q,hq⟩
  have ht := (I₀ x).zone_off N.T.sub v
  have he : N.data.offset + (I₀ x).t q.val = logFrameCoords N.data.w q.val := by
    rw [← N.coord _ hq,add_sub_cancel]
  have hu := (C'.on_zone N.T.le N.T.fits' N.T.sub hc v).2
  have hm := N.X.matrix_normal_le N.Y' N.T.pos N.T.le ht N.data.van hi j hu
  have eq : N.chart.coeff (𝒜).snc j u i q.val = N.X.matrix N.Y' N.T.pos N.T.le
      N.data.offset i ((I₀ x).t q.val) (Pi.single j 1) u := N.chart.coeff_apply (𝒜).snc v j u i
  rw [eq,← he]
  refine ⟨by rw [Pi.add_apply,N.data.van i hn,zero_add]; exact (ht i).2 hn,?_⟩
  exact (norm_le_pi_norm _ u).trans (hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdq hB.le) (norm_nonneg _)))

end Logged
end ChartLift
#print axioms GeneralChart.omitted_transition
#print axioms GeneralChart.hol_point_center
#print axioms ChartLift.derivative_bound
#print axioms ChartLift.Logged.coeff_estimate
end SelectedFrame.Restriction
end Positive.Active
end
