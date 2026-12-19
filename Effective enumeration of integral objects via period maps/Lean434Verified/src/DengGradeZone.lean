import DengChartColumns
import DengStepCoordinates
import DengGradeWeight

/-! # Uniform quotient coordinates on the actual resolved sheet

One open neighbourhood controls all columns and representatives, including
when the dimension of the graded piece is zero. The neighbourhood can be
shrunk to treat both grades of a differential simultaneously. -/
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

private theorem bounded_columns {X : Type} [TopologicalSpace X] {Y : Type} [NormedAddCommGroup Y]
    {d : ℕ} {v : Fin d → X → Y} {x : X} (h : ∀ i, ContinuousAt (v i) x) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 x, ∀ i, ‖v i z‖ ≤ B := by
  let B := ∑ i, ‖v i x‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B+1,by linarith,eventually_all.mpr fun i => ?_⟩
  have hi : ‖v i x‖ ≤ B := Finset.single_le_sum (f := fun i => ‖v i x‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  exact ((h i).tendsto.norm.eventually_lt_const (hi.trans_lt (lt_add_one _))).mono fun _ h => h.le

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

def zone (δ : ℝ) : Set D.Z.ratPt := I.C.patch ∩ I.t ⁻¹' interiorBox (I.n + I.C.dim) δ

omit [IsOpenImmersion j.hom] in
theorem zone_mem {δ : ℝ} (hδ : 0 < δ) : I.zone δ ∈ 𝓝 x := by
  have hc := crossing_coord D I.ι I.C
  have he : I.t x ∈ interiorBox (I.n + I.C.dim) δ := by
    rw [show I.t x = 0 from hc.1]; intro i; simpa using hδ
  exact inter_mem (I.C.open_patch.mem_nhds I.C.mem_patch)
    ((hc.2.1 I.C.mem_patch).continuousAt.preimage_mem_nhds (open_interiorBox.mem_nhds he))

omit [IsOpenImmersion j.hom] in
theorem zone_off {W : Set D.Z.ratPt} {δ : ℝ} (hw : W ⊆ I.zone δ)
    (q : OffOn (Set.range D.w.hom)ᶜ W) : I.t q.val.val ∈ sncBox (normalAxes I.n I.C.dim) δ := by
  have hp := hw q.property
  exact fun i => ⟨hp.2 i,((I.at_off hp.1 q.val.property).1 i).2⟩

omit [IsOpenImmersion j.hom] in
theorem point_coord {y : D.Z.ratPt} (hy : y ∈ I.C.patch) : I.point (I.t y) = y :=
  crossing_inv D I.ι I.C hy
end GeneralChart

namespace ChartLift
variable {r h D} {x : D.Z.ratPt} {p : ℤ} {b₁ l : ℕ} (C : r.ChartLift h D x p b₁ l)

/-- Ambient coordinates of lifts, with control modulo the entire higher step. -/
def Control (B : ℝ) (y : D.Z.ratPt) : Prop :=
    y ∈ C.A.U ∧ (∀ j, ‖C.vec j y‖ ≤ B) ∧ ∀ (u : Cn l) (v : Cn k₀),
      (∑ j, u j • C.vec j y) - v ∈ stepImage (𝒜) x (r.generalFibreStep h D (p+1)) y → ‖u‖ ≤ B * ‖v‖

theorem control_near (hb : b₁ = (I₀ x).m.rankAtCenter (p+1)) (hu : (I₀ x).RankBound (p+1)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, C.Control B y := by
  have hr : finrank ℂ (stepImage (𝒜) x (r.generalFibreStep h D (p+1)) x) = b₁ := by
    refine (r.generalFlag_normal h D (p+1) x hu).elim fun L hL => hL.elim fun v hv => ?_
    exact (stepImage_of_normal (𝒜) x (P := r.generalFibreStep h D (p+1)) (L := L) (v := v)
      ((𝒜).center x) hv.1 hv.2.2.2).2.trans hb.symm
  have hd := stepCoordinates_bound_of_rank (𝒜) x (P := r.generalFibreStep h D (p+1))
    (Q := r.generalFibreStep h D p) (r.generalFlag_succ h D p) C.A C.mem (C.reads x C.mem) hr
  have hc := bounded_columns (v := C.vec) fun j => (C.vec_hol j C.mem (I₀ x).C.mem_patch).continuousAt
  refine hd.elim fun B hB => hc.elim fun K hK => ⟨max B K,hB.1.trans_le (le_max_left _ _),?_⟩
  filter_upwards [C.A.op.mem_nhds C.mem,hK.2,hB.2] with y hy hyK hyB
  exact ⟨hy,fun i => (hyK i).trans (le_max_right _ _),fun u v hv => (hyB u v hv).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

theorem on_zone {δ : ℝ} (hle : δ ≤ (I₀ x).C.radius) (hf : C.Fits δ)
    {W : Set D.Z.ratPt} (hw : W ⊆ (I₀ x).zone δ) {B : ℝ} (hc : ∀ y ∈ W, C.Control B y)
    (q : OffOn Δ W) :
    let t := (I₀ x).t q.val.val
    let X := C.quotient hle hf
    (∀ j, ‖X.v j t‖ ≤ B) ∧ ∀ u : Cn l, ∀ v : Cn k₀,
      (∑ j, u j • X.v j t) - v ∈ (I₀ x).m.gauged (p+1) t → ‖u‖ ≤ B * ‖v‖ := by
  intro t X
  have ht := (I₀ x).zone_off hw q
  have eq : (I₀ x).point t = q.val.val := (I₀ x).point_coord (hw q.property).1
  have hs := (hf t ht).2.1
  rw [eq] at hs
  have he (j) : X.v j t = C.vec j q.val.val := congrArg (C.vec j) eq
  simp only [he,← hs]
  exact (hc _ q.property).2
end ChartLift

#print axioms GeneralChart.zone_mem
#print axioms GeneralChart.zone_off
#print axioms ChartLift.control_near
#print axioms ChartLift.on_zone
end SelectedFrame.Restriction
end Positive.Active
end
