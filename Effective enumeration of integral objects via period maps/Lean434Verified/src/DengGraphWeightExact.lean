import DengGraphWeightGlue
import DengGraphWeightSaturation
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

/-! # Intrinsic image of the compact determinant line

The submodule cut out by the punctured determinant direction is independent
of the marking and both local frames. It is a free rank-one module over the
*whole* local ring, even at a crossing of boundary components. -/

attribute [local instance] holLineStalkModule
local notation "C∞" => r.gradeReadings h D n Set.univ
local notation "s∞" => r.gradeReading h D n Set.univ
variable {U : Set D.Z.ratPt} {y : D.Z.ratPt}
    {v : (HolSheaf (Off D.boundary.divisor)).Rawˣ}
    {u : (HolSheaf D.Z.ratPt).Rawˣ} {N : D.Z.X.Line}
    {g : Off D.boundary.divisor → ℂ}

/-- The compact change of basis is surjective over the analytic local ring. -/
theorem gradeStalkMap_range (N : D.Z.X.Line) (u : (HolSheaf D.Z.ratPt).Rawˣ)
    (hw : (C∞).Weight ((s∞) v.val) y) :
    LinearMap.range (r.gradeStalkMap h D n N u hw) =
      LinearMap.range (FilteredReadings.line hw) := by
  ext t
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(u⁻¹).val y * (show (HolSheaf D.Z.ratPt) y from x), rfl⟩
  rintro ⟨x,rfl⟩
  refine ⟨u.val y * (show (HolSheaf D.Z.ratPt) y from x), ?_⟩
  apply congrArg (FilteredReadings.line hw)
  change (u⁻¹).val y * (u.val y * (show (HolSheaf D.Z.ratPt) y from x)) = _
  rw [← mul_assoc, show (u⁻¹).val y * u.val y = 1 from congrFun (Units.inv_mul u) y, one_mul]

/-- Only the direction on the complement is prescribed. Neither a growth
condition on the coefficient nor any regularity hypothesis is needed. -/
def gradeDirection (y : D.Z.ratPt) (t : (C∞).stalk y) : Prop :=
  ∃ f : OffOn Δ Set.univ → ℂ, t.val = ↑(fun p ↦ f p • (s∞) 1 p)

theorem gradeDirection_frame (t : (C∞).stalk y) (v : (HolSheaf Ω).Rawˣ) :
    r.gradeDirection h D n y t ↔
      ∃ f : OffOn Δ Set.univ → ℂ, t.val = ↑(fun p ↦ f p • (s∞) v.val p) := by
  have he (p : OffOn Δ Set.univ) := r.gradeReading_scale h D n p 1 v.val (vals v.val p.val) (by simp)
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun p ↦ f p / vals v.val p.val, hf.trans (Germ.coe_eq.mpr ?_)⟩
    filter_upwards with p
    rw [he, smul_smul, div_mul_cancel₀ _ (vals_ne v _)]
  rintro ⟨f,hf⟩
  refine ⟨fun p ↦ f p * vals v.val p.val, hf.trans (Germ.coe_eq.mpr ?_)⟩
  filter_upwards with p
  rw [he, smul_smul]

/-- The image is the full intersection with the punctured direction. -/
theorem gradeStalkMap_exact (N : D.Z.X.Line) (u : (HolSheaf D.Z.ratPt).Rawˣ)
    (ho : IsOpen U) (hy : y ∈ U)
    (hv : ∀ p : Ω, p.val ∈ U → ((P₊) ^ n).RegAt p v)
    (ha : Adapted Δ U (MetricCocycle.length ((w) ^ n) v))
    (hw : (C∞).Weight ((s∞) v.val) y) (t : (C∞).stalk y) :
    t ∈ LinearMap.range (r.gradeStalkMap h D n N u hw) ↔ r.gradeDirection h D n y t := by
  rw [r.gradeStalkMap_range h D n N u hw, r.gradeDirection_frame h D n t v]
  exact r.gradeReading_range h D n isOpen_univ (Set.mem_univ y) ho hy hv ha hw t

/-- One common marking on the complement determines all the compact stalk
maps uniquely. Their image does not depend on the marking. -/
theorem gradeStalk_exact
    (hg : Presents Δ ((P₊) ^ n) N g (fun U v ↦ Adapted Δ U (MetricCocycle.length ((w) ^ n) v)))
    (y : D.Z.ratPt) :
    ∃! A : (D.Z.holLine cxPt N).toMod y →ₗ[HolOs y] (C∞).stalk y,
      Function.Injective A ∧
      (∀ t : (HolSheaf D.Z.ratPt).Raw, (D.Z.holLine cxPt N).RegAt y t →
        (A (t y)).val = ↑(r.gradeMarked h D n g t)) ∧
      ∀ t, t ∈ LinearMap.range A ↔ r.gradeDirection h D n y t := by
  obtain ⟨U,u,v,ho,hy,hu,hv,ha⟩ := hg y
  have hr := fun p hp ↦ (hv p hp).1
  have hw := r.gradeReading_local_weight h D n (v := v) ho hy hr (fun z hz hd a ↦ (ha z hz hd a).1)
  have hev : ∀ᶠ p in punct Δ y, vals v.val p = g p * vals u.val p.val := by
    filter_upwards [(punct_nhds Δ y).eventually (ho.eventually_mem hy)] with p hp using (hv p hp).2
  have eqn := fun t ht ↦ r.gradeStalkMap_marked h D n (hu y hy) hw hev (t := t) ht
  refine ⟨r.gradeStalkMap h D n N u hw, ⟨r.gradeStalkMap_injective h D n N u hw,eqn,
    r.gradeStalkMap_exact h D n N u ho hy hr ha hw⟩, ?_⟩
  intro A hA
  exact r.gradeStalkMap_ext h D n (N := N) fun t ht ↦ (hA.2.1 t ht).trans (eqn t ht).symm

end SelectedFrame.Restriction
end Positive.Active
end
