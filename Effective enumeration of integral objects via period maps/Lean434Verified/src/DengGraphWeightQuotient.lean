import DengGraphWeightSheaf
import DengGraphReadClosed
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option backward.isDefEq.respectTransparency false
open private locally_punctOn offOn_openEmbedding from DengLineMonic
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
/-- A nonzero analytic germ is nonzero on a locally dense part of the complement. -/
theorem punctOn_frequently_ne {a : HolOs y} (hD : SNC Y.π D) (hU : IsOpen U) (ha : a ≠ 0) :
    ∀ᶠ p in punctOn D y U, ∃ᶠ q in 𝓝 p, a.rep q.val.val ≠ 0 := by
  obtain ⟨_, n, _, hφ, _⟩ := snc_log_equation hD y
  obtain ⟨e, hy, _⟩ := hφ.exists_chart
  have hd : HasDim y n := ⟨e, hy⟩
  by_contra he
  apply ha
  rw [a.eq_zero_iff]
  apply hd.eventuallyEq a.holAt_rep regAt_const
  apply ((punct_nhds D y).comp (punctOn_val D y U)).frequently
  refine (not_eventually.mp he).mono ?_
  intro p hp
  rw [not_frequently] at hp
  change a.rep =ᶠ[𝓝 p.val.val] (fun _ ↦ 0)
  rw [← (offOn_openEmbedding hD.isClosed hU).map_nhds_eq p, EventuallyEq, eventually_map]
  filter_upwards [hp] with q hq
  simpa using hq
end Positive.Active.Deng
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
open private locally_punctOn from DengLineMonic
local notation "C∞" => r.gradeReadings h D n Set.univ
local notation "s∞" => r.gradeReading h D n Set.univ
variable {y : D.Z.ratPt}

/-- The direction extends across zeros of a germ. The storage gauge need
not be continuous. We test collinearity against a regular local frame. -/
theorem gradeDirection_cancel {a : HolOs y} (ha : a ≠ 0) (t : (C∞).stalk y)
    (ht : r.gradeDirection h D n y (a • t)) : r.gradeDirection h D n y t := by
  classical
  obtain ⟨s,hs,he⟩ := t.property
  obtain ⟨f,hf⟩ := ht
  have eq : ∀ᶠ p in punctOn Δ y Set.univ, a.rep p.val.val • s p = f p • (s∞) 1 p := by
    change punctureHom Δ y Set.univ a • t.val = _ at hf
    rw [← he] at hf
    exact Germ.coe_eq.mp (show (↑((fun p : OffOn Δ Set.univ ↦ a.rep p.val.val) • s) :
        Germ (punctOn Δ y Set.univ) (E₊)) = ↑(fun p ↦ f p • (s∞) 1 p) from hf)
  have col : ∀ᶠ p in punctOn Δ y Set.univ, ∃ c : ℂ, s p = c • (s∞) 1 p := by
    filter_upwards [hs.1, locally_punctOn eq, punctOn_frequently_ne D.active_snc isOpen_univ ha]
      with p hp hq hn
    obtain ⟨v,hv⟩ := ((P₊) ^ n).exists_frame p.val
    have hscale (q : OffOn Δ Set.univ) := r.gradeReading_scale h D n q 1 v.val (vals v.val q.val) (by simp)
    suffices hc : ∃ c : ℂ, s p = c • (s∞) v.val p by
      obtain ⟨c,hc⟩ := hc
      exact ⟨c * vals v.val p.val, by rw [hc,hscale,smul_smul]⟩
    apply r.gradeReadings_collinear h D n p hp (r.gradeReading_lift h D n p hv)
      (r.gradeReading_ne h D n p v)
    refine (hn.and_eventually hq).mono ?_
    rintro q ⟨hnq,heq⟩
    refine ⟨(a.rep q.val.val)⁻¹ * (f q / vals v.val q.val), ?_⟩
    rw [hscale, ← smul_smul, smul_smul (f q / _) _ _, div_mul_cancel₀ _ (vals_ne v _),
      ← heq, inv_smul_smul₀ hnq]
  refine ⟨fun p ↦ if h : ∃ c : ℂ, s p = c • (s∞) 1 p then h.choose else 0, he.symm.trans ?_⟩
  apply Germ.coe_eq.mpr
  filter_upwards [col] with p hp
  rw [dite_eq_left hp]
  exact hp.choose_spec

/-- The quotient by the compact determinant image is torsion-free at
*every* centre, including intersections of boundary components. -/
theorem gradeImage_quotient_torsionFree {B : (C∞).toMod.Sub} (hb : r.gradeImage h D n B)
    (y : D.Z.ratPt) : Module.IsTorsionFree (HolOs y) (B.quotient y) := by
  obtain ⟨_, d, _, hφ, _⟩ := snc_log_equation D.active_snc y
  obtain ⟨e, hy, _⟩ := hφ.exists_chart
  let _ : IsDomain (HolOs y) := (show HasDim y d from ⟨e,hy⟩).isDomain_holOs
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro a t ht
  apply or_iff_not_imp_left.mpr
  intro ha
  obtain ⟨s,rfl⟩ := (Submodule.Quotient.mk_surjective (B y)) t
  apply (Submodule.Quotient.mk_eq_zero (B y)).mpr
  apply (hb y s).mpr
  apply r.gradeDirection_cancel h D n ha s
  apply (hb y _).mp
  exact (Submodule.Quotient.mk_eq_zero (B y)).mp ht

end SelectedFrame.Restriction
end Positive.Active
end
