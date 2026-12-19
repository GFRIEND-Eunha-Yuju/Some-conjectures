import DengGraphWeightExact
import DengFilteredSheaf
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

/-! # The prolongation as a subsheaf of actual filtered readings

The stalk formula is valid for every raw section at every point of regularity.
It provides the *same* punctured representative around the point. In particular
the inverse from the image is a sheaf morphism, not just a family of inverses. -/

local notation "C∞" => r.gradeReadings h D n Set.univ
variable {N : D.Z.X.Line} {g : Off D.boundary.divisor → ℂ}

/-- Identify the actual image on the open complement, without any reference
in its definition to an extension, an exponent bound, or a marking. -/
def gradeImage (B : ((C∞).toMod).Sub) : Prop :=
  ∀ (y : D.Z.ratPt) (t : (C∞).stalk y), t ∈ B y ↔ r.gradeDirection h D n y t

def gradeSheafMarked (N : D.Z.X.Line) (g : Ω → ℂ)
    (A : (D.Z.holLine cxPt N).toMod.Hom ((C∞).toMod)) : Prop :=
  ∀ (y : D.Z.ratPt) (t : (HolSheaf D.Z.ratPt).Raw), (D.Z.holLine cxPt N).RegAt y t →
    (A y (t y)).val = ↑(r.gradeMarked h D n g t)

theorem gradeSheafMarked_unique {A B : ((D.Z.holLine cxPt N).toMod).Hom ((C∞).toMod)}
    (ha : r.gradeSheafMarked h D n N g A) (hb : r.gradeSheafMarked h D n N g B) : A = B := by
  refine ModSh.Hom.ext (funext fun y ↦ ?_)
  exact r.gradeStalkMap_ext h D n (N := N) fun t ht ↦ (ha y t ht).trans (hb y t ht).symm

theorem gradeImage_unique {A B : ((C∞).toMod).Sub}
    (ha : r.gradeImage h D n A) (hb : r.gradeImage h D n B) : A = B := by
  exact ModSh.Sub.ext (funext fun y ↦ Submodule.ext fun t ↦ (ha y t).trans (hb y t).symm)

/-- The marked compact analytic line embeds into the sheaf of weight-zero
filtered readings, with image cut out by the intrinsic punctured direction. -/
theorem gradeSheaf_exact
    (hg : Presents Δ ((P₊) ^ n) N g (fun U v ↦ Adapted Δ U (MetricCocycle.length ((w) ^ n) v))) :
    ∃! A : ((D.Z.holLine cxPt N).toMod).Hom ((C∞).toMod), r.gradeSheafMarked h D n N g A ∧
      A.ker = ⊥ ∧ r.gradeImage h D n A.range := by
  choose f hf using fun y ↦ (r.gradeStalk_exact h D n hg y).exists
  have hr : ((D.Z.holLine cxPt N).toMod).HomRegOn ((C∞).toMod) Set.univ f := by
    intro y _ t ht
    apply (C∞).regAt_iff.mpr
    refine ⟨r.gradeMarked h D n g t, ?_⟩
    filter_upwards [Sheets.RegAt.eventually ht] with z hz using ((hf z).2.1 t hz).symm
  have hm : r.gradeSheafMarked h D n N g hr.hom := fun y ↦ (hf y).2.1
  refine ⟨hr.hom, ⟨hm, hr.hom.ker_eq_bot.mpr (fun y ↦ (hf y).1), fun y ↦ (hf y).2.2⟩, ?_⟩
  exact fun A hA ↦ r.gradeSheafMarked_unique h D n hA.1 hm

/-- A subsheaf specified solely by the punctured direction is isomorphic to
the compact line. The equivalence intertwines the given marking. -/
theorem gradeImage_equiv
    (hg : Presents Δ ((P₊) ^ n) N g (fun U v ↦ Adapted Δ U (MetricCocycle.length ((w) ^ n) v)))
    {B : ((C∞).toMod).Sub} (hb : r.gradeImage h D n B) :
    ∃ e : ((D.Z.holLine cxPt N).toMod).Equiv B.mod, r.gradeSheafMarked h D n N g (B.subtype.comp e.toHom) := by
  obtain ⟨A,⟨hm,hk,ha⟩,-⟩ := r.gradeSheaf_exact h D n hg
  obtain rfl := r.gradeImage_unique h D n ha hb
  let f := A.codRestrict A.range (fun _ x ↦ ⟨x,rfl⟩)
  have hf (y : D.Z.ratPt) : Function.Bijective (f y) := by
    constructor
    · exact fun x x' he ↦ (A.ker_eq_bot.mp hk y) (congrArg Subtype.val he)
    rintro ⟨t,x,hx⟩
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨ModSh.Equiv.ofBijective f hf,hm⟩

theorem gradeImage_exists (hp : Prolongs Δ ((P₊) ^ n) ((w) ^ n) N) :
    ∃! B : ((C∞).toMod).Sub, r.gradeImage h D n B := by
  obtain ⟨g,hg⟩ := hp
  obtain ⟨A,⟨_,_,ha⟩,-⟩ := r.gradeSheaf_exact h D n hg
  exact ⟨A.range,ha,fun B hb ↦ r.gradeImage_unique h D n hb ha⟩

end SelectedFrame.Restriction
end Positive.Active
end
