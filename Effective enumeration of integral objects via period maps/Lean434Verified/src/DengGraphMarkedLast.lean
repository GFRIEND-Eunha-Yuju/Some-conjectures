import DengGraphWeightDegree
import DengGraphDeepChoice
import DengGraphWeightEmbedded

/-! # The last nonzero order of the actual marked determinant

All tangent lists are in the tangent space at their own centre. Maximality
is global on the chosen sheet, not point by point. The resulting subspace
at each centre lies in the joint kernel of all actual Higgs operators; the
subspace is nonzero somewhere. No algebraic Higgs system is an input.
-/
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
local notation "C₊" => r.positiveCocycle h D
local notation "P₊" => r.positiveLine h D
local notation "E₊" => Flat (σ₊) E₀

open Deng.GraphReadChart Deng.TensorGrading ImmersedPolarized Q478.Twelve.PolarizedDifferential
open GriffithsPatch
attribute [local instance] SheetModel.integral SheetModel.smooth SheetModel.proj
local notation "𝓟" => OffOn Δ Set.univ
local notation "s∞" => r.gradeReading h D n Set.univ
local notation "H₀" => r.readingHiggs h D n

/-- At each point use the same storage as the marked inclusion. -/
def markedIterate (x : 𝓟) (l : List (Tg x.val.val)) : E₊ :=
  (l.map ((H₀) x)).prod ((s∞) 1 x)

theorem markedIterate_ne_nil (x : 𝓟) : r.markedIterate h D n x [] ≠ 0 :=
  r.gradeReading_ne h D n x 1

/-- A regular local generator can be used for the membership test, even
though the unit in the formula for `markedIterate` need not be regular. -/
theorem gradeReading_one_mem (x : 𝓟) :
    (s∞) 1 x ∈ (r.gradeReadings h D n Set.univ).valueSpace x := by
  obtain ⟨v,hv⟩ := ((P₊)^n).exists_frame x.val
  have he := r.gradeReading_scale h D n x v.val 1 (vals v.val x.val)⁻¹ (by
    simp [vals_ne v x.val])
  rw [he]
  exact Submodule.smul_mem _ _ (r.gradeReading_lift h D n x hv).mem_valueSpace

theorem markedIterate_mem (x : 𝓟) (l : List (Tg x.val.val)) :
    r.markedIterate h D n x l ∈
      (r.degreeReadings h D n (((p₊) : ℤ) - l.length) Set.univ).valueSpace x :=
  r.readingHiggs_prod_mem h D n (k := (p₊)) (r.gradeReading_one_mem h D n x) l

theorem markedIterate_zero (x : 𝓟) (l : List (Tg x.val.val)) (hl : (p₊) < l.length) :
    r.markedIterate h D n x l = 0 :=
  r.readingHiggs_prod_zero h D n (k := (p₊)) (r.gradeReading_one_mem h D n x) l (Int.ofNat_lt.mpr hl)

/-- The last order tests the actual compact-line marking for every raw
section by linearity. In particular nonzero scalings do not change it. -/
theorem gradeMarked_iterate (g : Ω → ℂ) (t : (HolSheaf D.Z.ratPt).Raw)
    (x : 𝓟) (l : List (Tg x.val.val)) :
    (l.map ((H₀) x)).prod (r.gradeMarked h D n g t x) =
      (g x.val * vals t x.val.val) • r.markedIterate h D n x l :=
  map_smul _ _ _

theorem gradeMarked_iterate_ne_iff {g : Ω → ℂ} (hg : ∀ x, g x ≠ 0)
    (t : (HolSheaf D.Z.ratPt).Rawˣ) (x : 𝓟) (l : List (Tg x.val.val)) :
    (l.map ((H₀) x)).prod (r.gradeMarked h D n g t.val x) ≠ 0 ↔
      r.markedIterate h D n x l ≠ 0 := by
  rw [r.gradeMarked_iterate h D n]
  exact ⟨fun hn he ↦ hn (by rw [he,smul_zero]), smul_ne_zero (mul_ne_zero (hg _) (vals_ne t _))⟩

/-- The span of the readings of a fixed length; no generic-rank or local
freeness assertion is made in its definition. -/
def markedSpan (k : ℕ) (x : 𝓟) : Submodule ℂ (E₊) :=
  Submodule.span ℂ {z | ∃ l : List (Tg x.val.val), l.length = k ∧ r.markedIterate h D n x l = z}

theorem markedSpan_le (k : ℕ) (x : 𝓟) :
    r.markedSpan h D n k x ≤ (r.degreeReadings h D n (((p₊) : ℤ) - k) Set.univ).valueSpace x := by
  apply Submodule.span_le.mpr
  rintro z ⟨l,rfl,rfl⟩
  exact r.markedIterate_mem h D n x l

theorem markedSpan_succ (k : ℕ) (x : 𝓟) (u : Tg x.val.val) :
    r.markedSpan h D n k x ≤ (r.markedSpan h D n (k+1) x).comap ((H₀) x u) := by
  apply Submodule.span_le.mpr
  rintro z ⟨l,rfl,rfl⟩
  exact Submodule.subset_span (show ∃ t : List (Tg x.val.val), t.length = l.length + 1 ∧
    r.markedIterate h D n x t = (H₀) x u (r.markedIterate h D n x l) from ⟨u::l,rfl,rfl⟩)

/-- One and the same order works at all points. Longer words vanish, not
merely words obtained by repeating a single tangent vector. -/
theorem exists_marked_last : ∃ k ≤ (p₊),
    (∃ x : 𝓟, r.markedSpan h D n k x ≠ ⊥) ∧
    (∀ (x : 𝓟) (u : Tg x.val.val), r.markedSpan h D n k x ≤ LinearMap.ker ((H₀) x u)) ∧
    (∀ j, k < j → ∀ x : 𝓟, r.markedSpan h D n j x = ⊥) := by
  classical
  let Q := fun m : ℕ ↦ ∃ x : 𝓟, r.markedSpan h D n m x ≠ ⊥
  have h0 : Q 0 := by
    obtain ⟨p⟩ := MetricCocycle.exists_off D.active_snc
    let x : 𝓟 := ⟨p,Set.mem_univ _⟩
    refine ⟨x,fun he ↦ r.markedIterate_ne_nil h D n x ?_⟩
    have hm : r.markedIterate h D n x [] ∈ r.markedSpan h D n 0 x :=
      Submodule.subset_span ⟨[],rfl,rfl⟩
    rwa [he,Submodule.mem_bot] at hm
  let k := Nat.findGreatest Q (p₊)
  have hz : ∀ j, k < j → ∀ x : 𝓟, r.markedSpan h D n j x = ⊥ := by
    intro j hj x
    by_cases hle : j ≤ (p₊)
    · exact not_ne_iff.mp fun hn ↦ Nat.findGreatest_is_greatest hj hle ⟨x,hn⟩
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro z ⟨l,rfl,rfl⟩
    exact (Submodule.mem_bot ℂ).mpr (r.markedIterate_zero h D n x l (not_le.mp hle))
  refine ⟨k,Nat.findGreatest_le _,Nat.findGreatest_spec (Nat.zero_le _) h0,?_,hz⟩
  intro x u z hmem
  have hm : (H₀) x u z ∈ r.markedSpan h D n (k+1) x := r.markedSpan_succ h D n k x u hmem
  rw [hz _ (Nat.lt_succ_self k),Submodule.mem_bot] at hm
  exact hm

end SelectedFrame.Restriction
end Positive.Active
end
