import DengGraphReadScalar
import DengFilteredCompare
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "p₊" => index n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "Δ" => D.boundary.divisor
local notation "w" => r.positiveWeight h D
local notation "C₊" => r.positiveCocycle h D
local notation "P₊" => r.positiveLine h D
local notation "E₊" => Flat (σ₊) E₀

/-! # Exact saturation of the adapted determinant line in the zero-weight stalk

The lift test on the actual tensor filtration supplies holomorphicity of the
coefficient off the boundary. The strict dual exponent supplies the margin for
removal, including at crossings. No regularity of the storage coordinates is used. -/

variable {U W : Set D.Z.ratPt} {y : D.Z.ratPt} {v : (HolSheaf (Off D.boundary.divisor)).Rawˣ}
local notation "Cᵤ" => r.gradeReadings h D n U
local notation "sᵤ" => r.gradeReading h D n U

/-- An adapted local frame is saturated even for a section vanishing at some
or all points. Its coefficient is determined in the full analytic local ring. -/
theorem gradeReading_remove (ho : IsOpen U) (hy : y ∈ U) (ho' : IsOpen W) (hy' : y ∈ W)
    (hv : ∀ p : Ω, p.val ∈ W → ((P₊) ^ n).RegAt p v)
    (had : Adapted Δ W (MetricCocycle.length ((w) ^ n) v))
    (f : OffOn Δ U → ℂ)
    (hs : (Cᵤ).Weight (fun q ↦ f q • (sᵤ) v.val q) y) :
    ∃! b : HolOs y, ∀ᶠ q in punctOn Δ y U, b.rep q.val.val = f q := by
  have ht := (punct_nhds Δ y).comp (punctOn_val Δ y U)
  have hf : ∀ᶠ q in punctOn Δ y U, HolAt f q := by
    filter_upwards [hs.1, ht.eventually (ho'.eventually_mem hy')] with p hs' hp
    exact r.gradeReading_scalar_hol h D n p v (hv p.val hp) f hs'
  apply existsUnique_offOn_snc D.active_snc ho hy hf
  intro e
  by_cases hd : y.val.support ∈ Δ
  · obtain ⟨α,B,hα,hB,hb⟩ := (had y hy' hd e).2
    obtain ⟨A,hA,ha⟩ := hs.2.self_of_nhds e ((1 - α)/2) (half_pos (sub_pos.mpr hα))
    refine ⟨α + (1 - α)/2, B*A, by linarith, mul_pos hB hA, ?_⟩
    have hp := (punct_val Δ y).eventually (e.pos D.active_snc.isClosed)
    filter_upwards [(punctOn_val Δ y U).eventually hb,ha,(punctOn_val Δ y U).eventually hp]
      with q hq hq' hr
    let l := MetricCocycle.length ((w) ^ n) v q.val
    have hl : 0 < l := mul_pos (norm_pos_iff.mpr (vals_ne v q.val))
      (pow_pos (r.positiveWeight_pos h D q.val) n)
    simp only [map_smul, norm_smul, gradeReading_length] at hq'
    have he : ‖f q‖ = l⁻¹ * (‖f q‖ * l) := by rw [mul_comm ‖f q‖, inv_mul_cancel_left₀ hl.ne']
    rw [he]
    refine (mul_le_mul hq hq' (mul_nonneg (norm_nonneg _) hl.le)
      ((inv_nonneg.mpr hl.le).trans hq)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add hr, neg_add]
  · let p : OffOn Δ U := ⟨⟨y,hd⟩,hy⟩
    have hp : HolAt f p := by
      rw [punctOn, punct, comap_comap, Deng.away, eventually_comap, eventually_nhdsWithin_iff] at hf
      exact hf.self_of_nhds hd p rfl
    have hp' : Tendsto (fun q : OffOn Δ U ↦ q) (punctOn Δ y U) (𝓝 p) :=
      tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr ht)
    refine ⟨0, ‖f p‖+1, zero_lt_one, by positivity, ?_⟩
    filter_upwards [(hp.continuousAt.tendsto.comp hp').norm.eventually_lt_const (lt_add_one _)] with q hq
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact hq.le

/-- The image is exactly the intersection of the punctured line and the
zero-weight stalk. The punctured coefficient is not assumed holomorphic. -/
theorem gradeReading_range (ho : IsOpen U) (hy : y ∈ U) (ho' : IsOpen W) (hy' : y ∈ W)
    (hv : ∀ p : Ω, p.val ∈ W → ((P₊) ^ n).RegAt p v)
    (had : Adapted Δ W (MetricCocycle.length ((w) ^ n) v))
    (hw : (Cᵤ).Weight ((sᵤ) v.val) y) (t : (Cᵤ).stalk y) :
    t ∈ LinearMap.range (FilteredReadings.line hw) ↔
      ∃ f : OffOn Δ U → ℂ, t.val = ↑(fun p ↦ f p • (sᵤ) v.val p) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨fun p ↦ a.rep p.val.val,rfl⟩
  rintro ⟨f,hf⟩
  have hs := FilteredReadings.mem_stalk_iff.mp (hf ▸ t.property :
    (↑(fun p ↦ f p • (sᵤ) v.val p) : Germ (punctOn Δ y U) (E₊)) ∈ (Cᵤ).stalk y)
  obtain ⟨a,ha,-⟩ := r.gradeReading_remove h D n ho hy ho' hy' hv had f hs
  refine ⟨a, Subtype.ext ?_⟩
  rw [hf]
  change (↑(fun p : OffOn Δ U ↦ a.rep p.val.val • (sᵤ) v.val p) :
    Germ (punctOn Δ y U) (E₊)) = _
  apply Germ.coe_eq.mpr
  filter_upwards [ha] with p hp using congrArg (fun c : ℂ ↦ c • (sᵤ) v.val p) hp

end SelectedFrame.Restriction
end Positive.Active
end
