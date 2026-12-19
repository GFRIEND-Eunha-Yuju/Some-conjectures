import DengGraphGradeRank
import DengGraphGradeScale

/-! # One determinant ordering for every resolved graph chart

The original quotient is connected, not necessarily its frame covering. Compare
ranks on the quotient first, then read them in each actual lift. No two resolved
charts need intersect, and no extension of a marking across a divisor is used.
-/
noncomputable section
open Module Filter Topology AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.SelectedFrame
open PathGeneration Higgs.Plucker PureFrameTate Deng
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec FinitePatch.irr
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V}

/-- The entire rank function descends through the open cover and is constant on
`P.O.ratPt`. In particular the chosen centres may lie in disjoint patches. -/
theorem GriffithsPatch.globalRanks (U T : F.GriffithsPatch P.wholeRefinement)
    (h : PureFrameGrading.Compatible b G F.A F.q) :
    SameStepRanks (U.D.flags h U.o.val) (T.D.flags h T.o.val) := by
  have := ret_ratPt_connected P.O
  choose A _ hA using GriffithsPatch.cover F P.wholeRefinement h
  let d (x : P.O.ratPt) := stepRank ((A x).D.flags h (A x).o.val)
  have eq (B : F.GriffithsPatch P.wholeRefinement) {x : P.O.ratPt} (hx : x ∈ B.domain h) :
      d x = stepRank (B.D.flags h B.o.val) := funext ((A x).ranks B h (hA x) hx rfl)
  have hc : IsLocallyConstant d := by
    refine (IsLocallyConstant.iff_eventually_eq d).mpr fun x ↦ ?_
    filter_upwards [((A x).isOpen_domain h).eventually_mem (hA x)] with y hy
    exact eq (A x) hy
  exact congrFun (((eq U (U.mem_domain h)).symm.trans
    (hc.apply_eq_of_preconnectedSpace U.o.val T.o.val)).trans (eq T (T.mem_domain h)))

namespace Restriction
variable (r : F.Restriction) (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "s₊" => (Finset.Ioc 0 (2 * width M))

/-- This choice is made on the original quotient, before any sheet model. -/
private def graphAnchor : F.GriffithsPatch P.wholeRefinement :=
  (GriffithsPatch.cover F P.wholeRefinement h r.o).choose

private def graphAnchorFlag := (r.graphAnchor h).D.flags h (r.graphAnchor h).o.val

/-- Common step dimensions, including the step just above the upper endpoint. -/
def graphStepRanks : ℤ → ℕ := stepRank (r.graphAnchorFlag h)

/-- Actual dimensions of the positive grades, retaining all zero-dimensional grades. -/
def graphGradeRanks (i : ↥s₊) : ℕ := finrank ℂ ((r.graphAnchorFlag h).grade i.val)

theorem graphRank_split (i : ↥s₊) :
    r.graphStepRanks h i.val = r.graphGradeRanks h i + r.graphStepRanks h (i.val + 1) :=
  stepRank_eq_grade_add (r.graphAnchorFlag h) i.val

/-- Put the grade first, followed by the next step, in the same order everywhere. -/
def graphOrders : GradeDet.Orders (r.graphStepRanks h) (r.graphGradeRanks h) :=
  fun i ↦ finSumFinEquiv.trans (finCongr (r.graphRank_split h i).symm)

/-- The representative need not vary continuously: compare it pointwise to the
sheet through its projection using the actual linear identification. -/
theorem graphStepRanks_eq_effective (y : r.V) (k : ℤ) :
    r.graphStepRanks h k = finrank ℂ ((effective F.C h (r.representative y)).step k) := by
  obtain ⟨U, _, hx⟩ := GriffithsPatch.cover F P.wholeRefinement h (r.v y)
  refine ((r.graphAnchor h).globalRanks U h k).trans ?_
  refine (stepRank_eq (U.in_graph h hx) k).symm.trans ?_
  have hu := U.in_sheet h hx
  unfold stepRank
  rw [(BaseChart.effective_sheet r h U hu (y := y) rfl).1 k]
  exact ((BaseChart.fromSheet r U b hu (y := y) rfl).ofSubmodule' _).finrank_eq

theorem graphGradeRanks_eq_effective (y : r.V) (i : ↥s₊) :
    r.graphGradeRanks h i = finrank ℂ ((effective F.C h (r.representative y)).piece i.val) := by
  have e := r.graphRank_split h i
  rw [r.graphStepRanks_eq_effective h y, r.graphStepRanks_eq_effective h y,
    WindowWeights.rank_step (effective F.C h (r.representative y)) i.val] at e
  exact (Nat.add_right_cancel e).symm

namespace ResolvedPluckerChart
variable {r h} {Y A : SchFT ℂ} {j : P.O ⟶ Y} {π : A ⟶ P.O} {m : ℕ}
    {D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m}
    (I K : r.ResolvedPluckerChart h D) {p : D.Z.ratPt}

/-- In the direction required by `GradeDet.scale` and `graphTensor`. -/
theorem graphStepRanks_eq (k : ℤ) : r.graphStepRanks h k = stepRank I.baseFlag k :=
  (r.graphStepRanks_eq_effective h I.y k).trans (I.stepRank_effective k).symm

theorem graphGradeRanks_eq (i : ↥s₊) :
    r.graphGradeRanks h i = finrank ℂ (I.baseFlag.grade i.val) :=
  (r.graphGradeRanks_eq_effective h I.y i).trans (I.gradeRank_effective i.val).symm

theorem globalRanks : SameStepRanks I.baseFlag K.baseFlag :=
  fun k ↦ (I.graphStepRanks_eq k).symm.trans (K.graphStepRanks_eq k)

/-- Recentring the same marked patch gives the comparison on all of `I.W`,
not just the part seen by the graph basis at the original centre. -/
theorem graphStepRanks_at (hp : p ∈ I.W) (k : ℤ) :
    r.graphStepRanks h k = stepRank (I.patch.flag p) k :=
  graphStepRanks_eq { I with center := p, mem := hp } k

theorem graphGradeRanks_at (hp : p ∈ I.W) (i : ↥s₊) :
    r.graphGradeRanks h i = finrank ℂ ((I.patch.flag p).grade i.val) :=
  graphGradeRanks_eq { I with center := p, mem := hp } i

/-- Pointwise bases of the genuine grades. No holomorphic splitting is asserted. -/
def graphGradeFramesOn (hp : p ∈ I.W) :
    GradeDet.Frames (I.patch.flag p) (r.graphGradeRanks h) :=
  fun i ↦ finBasisOfFinrankEq ℂ _ (I.graphGradeRanks_at hp i).symm

def graphGradeFrames (hp : p ∈ I.domain) :
    GradeDet.Frames (I.patch.flag p) (r.graphGradeRanks h) :=
  I.graphGradeFramesOn hp.1

#print axioms GriffithsPatch.globalRanks
#print axioms graphOrders
#print axioms graphStepRanks_eq_effective
#print axioms graphGradeRanks_eq_effective
#print axioms globalRanks
#print axioms graphStepRanks_at
#print axioms graphGradeRanks_at
#print axioms graphGradeFrames
end ResolvedPluckerChart
end Restriction
end Positive.Active.SelectedFrame
end
