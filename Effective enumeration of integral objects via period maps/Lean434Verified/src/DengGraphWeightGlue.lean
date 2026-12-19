import DengGraphWeightStalk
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

/-! # The compact line acts on the same punctured germ in every frame

Use the full punctured filter at each point. A local generator is needed
only near the centre, and the image of any regular section can be read in
terms of its marked values. Thus no choices of open set or local generator
occur in the resulting homomorphism of analytic stalks. -/

local notation "C∞" => r.gradeReadings h D n Set.univ
local notation "s∞" => r.gradeReading h D n Set.univ
variable {U : Set D.Z.ratPt} {y : D.Z.ratPt}
    {v : (HolSheaf (Off D.boundary.divisor)).Rawˣ}
    {u : (HolSheaf D.Z.ratPt).Rawˣ} {N : D.Z.X.Line}

/-- Homogeneity does not use holomorphicity of the orthogonal projection. -/
theorem gradeReading_scale (p : OffOn Δ Set.univ) (s t : (HolSheaf Ω).Raw) (c : ℂ)
    (he : vals t p.val = c * vals s p.val) : (s∞) t p = c • (s∞) s p := by
  simp only [gradeReading, ResolvedPluckerChart.gradeSection, ResolvedPluckerChart.gradeValue,
    ResolvedPluckerChart.coefficient, he, mul_div_assoc, ← smul_smul]
  exact smul_comm _ _ _

/-- The whole neighbourhood need not have a single regular frame. -/
theorem gradeReading_local_weight (ho : IsOpen U) (hy : y ∈ U)
    (hs : ∀ p : Ω, p.val ∈ U → ((P₊) ^ n).RegAt p v)
    (hu : Upper Δ U (MetricCocycle.length ((w) ^ n) v)) :
    (C∞).Weight ((s∞) v.val) y := by
  constructor
  · have ht := (punct_nhds Δ y).comp (punctOn_val Δ y Set.univ)
    filter_upwards [ht.eventually (ho.eventually_mem hy)] with p hp
    exact r.gradeReading_lift h D n p (hs p.val hp)
  filter_upwards [ho.eventually_mem hy] with z hz a
  simp only [gradeReading_length]
  exact (Slow.off_restrict_iff a (Filter.univ_mem : Set.univ ∈ 𝓝 z) _).mp
    (hu.slow_all D.active_snc.isClosed (r.positive_regularWeight h D n) hs hz a)

local instance holLineStalkModule {X : Type} [TopologicalSpace X] [Plots X]
    (L : HolLine X) (x : X) : Module (HolOs x) (L.toMod x) :=
  inferInstanceAs (Module (HolOs x) (HolOs x))

/-- In an actual compact frame the inverse frame germ acts by multiplication.
The domain is the stalk of the analytification, not an abstract free line. -/
def gradeStalkMap (N : D.Z.X.Line) (u : (HolSheaf D.Z.ratPt).Rawˣ)
    (hw : (C∞).Weight ((s∞) v.val) y) :
    (D.Z.holLine cxPt N).toMod y →ₗ[HolOs y] (C∞).stalk y :=
  (FilteredReadings.line hw).comp (LinearMap.mulLeft (HolOs y) (show HolOs y from (u⁻¹).val y))

theorem gradeStalkMap_injective (N : D.Z.X.Line) (u : (HolSheaf D.Z.ratPt).Rawˣ)
    (hw : (C∞).Weight ((s∞) v.val) y) :
    Function.Injective (r.gradeStalkMap h D n N u hw) := by
  have hi := FilteredReadings.line_injective hw D.active_snc isOpen_univ (Set.mem_univ y)
    (Eventually.of_forall fun p ↦ r.gradeReading_ne h D n p v)
  intro a b he
  exact (Pi.isUnit_iff.mp (u⁻¹).isUnit y).mul_right_inj.mp (hi he)

theorem gradeStalkMap_regular (hu : (D.Z.holLine cxPt N).RegAt y u)
    (hw : (C∞).Weight ((s∞) v.val) y)
    {t : (HolSheaf D.Z.ratPt).Raw} (ht : (D.Z.holLine cxPt N).RegAt y t) :
    r.gradeStalkMap h D n N u hw (t y) =
      FilteredReadings.line hw (holGerm y (vals t / vals u.val)) := by
  apply congrArg (FilteredReadings.line hw)
  rw [div_eq_mul_inv, ← vals_inv, ← map_mul, mul_comm t]
  exact (HolSheaf.regAt_values ((LineBundle.RegAt.frame_iff hu).mp ht)).2.symm

/-- Even when the storage gauge is discontinuous, this is a *single*
representative of the image of a raw section on its locus of regularity. -/
def gradeMarked (g : Ω → ℂ) (t : (HolSheaf D.Z.ratPt).Raw) (p : OffOn Δ Set.univ) : E₊ :=
  (g p.val * vals t p.val.val) • (s∞) 1 p

variable {g : Off D.boundary.divisor → ℂ}

theorem gradeStalkMap_marked (hu : (D.Z.holLine cxPt N).RegAt y u)
    (hw : (C∞).Weight ((s∞) v.val) y)
    (hv : ∀ᶠ p in punct Δ y, vals v.val p = g p * vals u.val p.val)
    {t : (HolSheaf D.Z.ratPt).Raw} (ht : (D.Z.holLine cxPt N).RegAt y t) :
    (r.gradeStalkMap h D n N u hw (t y)).val = ↑(r.gradeMarked h D n g t) := by
  rw [r.gradeStalkMap_regular h D n hu hw ht]
  let c := holGerm y (vals t / vals u.val)
  change (↑((fun p : OffOn Δ Set.univ ↦ c.rep p.val.val) • (s∞) v.val) :
    Germ (punctOn Δ y Set.univ) (E₊)) = ↑(r.gradeMarked h D n g t)
  apply Germ.coe_eq.mpr
  have htend := (punct_nhds Δ y).comp (punctOn_val Δ y Set.univ)
  filter_upwards [htend.eventually (rep_holGerm (holAt_ratio ht hu)),
    (punctOn_val Δ y Set.univ).eventually hv] with p hp he
  have hs := r.gradeReading_scale h D n p 1 v.val (vals v.val p.val) (by simp)
  change c.rep p.val.val = vals t p.val.val / vals u.val p.val.val at hp
  change vals v.val p.val = _ at he
  simp only [Pi.smul_apply', gradeMarked, hp, hs, smul_smul, he]
  rw [← mul_assoc, mul_comm (_ / _) (g p.val), mul_assoc, div_mul_cancel₀ _ (vals_ne u _)]

/-- A stalk map from a line is determined by its values on regular sections. -/
theorem gradeStalkMap_ext {A B : (D.Z.holLine cxPt N).toMod y →ₗ[HolOs y] (C∞).stalk y}
    (e : ∀ t : (HolSheaf D.Z.ratPt).Raw, (D.Z.holLine cxPt N).RegAt y t →
      (A (t y)).val = (B (t y)).val) : A = B := by
  obtain ⟨u,hu⟩ := (D.Z.holLine cxPt N).exists_frame y
  have he : A (u.val y) = B (u.val y) := Subtype.ext (e _ hu)
  apply LinearMap.ext
  intro x
  let a : HolOs y := (u⁻¹).val y * (show (HolSheaf D.Z.ratPt) y from x)
  have hax : a • (show (D.Z.holLine cxPt N).toMod y from u.val y) = x := by
    change ((u⁻¹).val y * (show (HolSheaf D.Z.ratPt) y from x)) * u.val y = _
    have eh : (u⁻¹).val y * u.val y = 1 := congrFun (Units.inv_mul u) y
    rw [mul_right_comm, eh, one_mul]
  rw [← hax, map_smul, map_smul, he]

/-- The marked representative specifies an intrinsic monomorphism at
all centres, independent of any of the compact or punctured frames. -/
theorem gradeStalk_presents
    (hg : Presents Δ ((P₊) ^ n) N g (fun U v ↦ Upper Δ U (MetricCocycle.length ((w) ^ n) v)))
    (y : D.Z.ratPt) :
    ∃! A : (D.Z.holLine cxPt N).toMod y →ₗ[HolOs y] (C∞).stalk y,
      Function.Injective A ∧ ∀ t : (HolSheaf D.Z.ratPt).Raw, (D.Z.holLine cxPt N).RegAt y t →
        (A (t y)).val = ↑(r.gradeMarked h D n g t) := by
  obtain ⟨U,u,v,ho,hy,hu,hv,ha⟩ := hg y
  have hw := r.gradeReading_local_weight h D n (v := v) ho hy (fun p hp ↦ (hv p hp).1) ha
  have hev : ∀ᶠ p in punct Δ y, vals v.val p = g p * vals u.val p.val := by
    filter_upwards [(punct_nhds Δ y).eventually (ho.eventually_mem hy)] with p hp using (hv p hp).2
  have eqn := fun t ht ↦ r.gradeStalkMap_marked h D n (hu y hy) hw hev (t := t) ht
  refine ⟨r.gradeStalkMap h D n N u hw, ⟨r.gradeStalkMap_injective h D n N u hw,eqn⟩, ?_⟩
  intro A hA
  exact r.gradeStalkMap_ext h D n (N := N) fun t ht ↦ (hA.2 t ht).trans (eqn t ht).symm

theorem gradeStalk_prolongs (hp : Prolongs Δ ((P₊) ^ n) ((w) ^ n) N) :
    ∃ g : Ω → ℂ, (∀ p, g p ≠ 0) ∧ ∀ y : D.Z.ratPt,
      ∃! A : (D.Z.holLine cxPt N).toMod y →ₗ[HolOs y] (C∞).stalk y,
        Function.Injective A ∧ ∀ t : (HolSheaf D.Z.ratPt).Raw, (D.Z.holLine cxPt N).RegAt y t →
          (A (t y)).val = ↑(r.gradeMarked h D n g t) := by
  obtain ⟨g,hg⟩ := hp
  refine ⟨g,hg.ne,r.gradeStalk_presents h D n ?_⟩
  intro y
  obtain ⟨U,u,v,ho,hy,hu,hv,ha⟩ := hg y
  exact ⟨U,u,v,ho,hy,hu,hv,fun z hz hd a ↦ (ha z hz hd a).1⟩

end SelectedFrame.Restriction
end Positive.Active
end
