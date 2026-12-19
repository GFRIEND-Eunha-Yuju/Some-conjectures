import DengGraphReadChart
import DengGraphHorizontal

/-! # The actual fibre operators on the tensor system of graded readings

The underlying marked tensor representation is fixed throughout. Only the
filtration test and its quotient projector vary with the degree. The Higgs
operator below is the derivative of the given period maps in these markings,
not a chosen lowering map. These are pointwise statements; passing to the
sheaf of slow sections requires separate analytic estimates.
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

/-- Graded readings for every degree of the *same* tensor power. -/
def degreeReadings (k : ℤ) (U : Set D.Z.ratPt) :=
  { r.gradeReadings h D n U with
    step := fun I p ↦ (total (T₊) (I.patch.flag p.val.val)).step k
    proj := fun I p ↦ (total (T₊) (I.patch.flag p.val.val)).proj k }

theorem degreeReadings_initial (U : Set D.Z.ratPt) :
    r.degreeReadings h D n (p₊) U = r.gradeReadings h D n U := rfl

variable {U : Set D.Z.ratPt}
local notation "Cᵤ" => r.gradeReadings h D n U
local notation "Cₖ" k => r.degreeReadings h D n k U

/-- The intrinsic linear operator in storage coordinates. -/
def readingHiggs (p : OffOn Δ U) : Tg p.val.val →ₗ[ℂ] Module.End ℂ (E₊) :=
  (tensorHiggs (T₊)).comp (differential ((C₊).anchor p.val).patch.flag p.val.val)

namespace ResolvedPluckerChart
open private map_ordered_higgs sheet_tangent_plot grade_below_zero from DengGraphHorizontal
open private tensorChange_read from DengGraphReadChart
variable {r h D} (I : r.ResolvedPluckerChart h D) {p : OffOn D.boundary.divisor U}

/-- Membership can be computed in any one of the flat markings, at any grade. -/
theorem degree_mem_iff (hi : p.val.val ∈ I.domain) (k : ℤ) (z : E₊) :
    z ∈ (Cₖ k).valueSpace p ↔ (Cᵤ).read I p hi z ∈
      TensorGrading.grade (T₊) (I.patch.flag p.val.val).grade k := by
  simp only [FilteredReadings.valueSpace, Submodule.mem_iInf]
  let T := total (T₊) (I.patch.flag p.val.val)
  constructor
  · intro hz
    obtain ⟨v, _, hv⟩ := hz I hi
    exact hv ▸ (show (Cₖ k).proj I p v ∈ T.piece k from T.proj_mem _ _)
  · intro hz K hk
    change p.val.val ∈ K.domain at hk
    let v := (Cᵤ).read I p hi z
    have hv : v ∈ T.piece k := hz
    have he : T.proj k v = v := (T.proj_piece _ _ _ hv).trans (ite_eq_left rfl)
    obtain ⟨hc, hm⟩ := I.preserves K hi.1 hk.1
    have ht := GraphReadChart.transport (ι := T₊) (k := k) hc hm (v := v)
      (T.piece_le_step le_rfl hv)
    refine ⟨_,ht.1,ht.2.trans ?_⟩
    exact (congrArg (PiTensorProduct.map (fun _ : T₊ ↦ (I.change K hi.1 hk.1).toLinearMap))
      he).trans (tensorChange_read n I K hi hk z)

omit [IsOpenImmersion j.hom] in
theorem differential_lowers {q : D.Z.ratPt} (hi : q ∈ I.W) (u : Tg q) (k : ℤ)
    (v : E₀) (hv : v ∈ (I.patch.flag q).grade k) :
    differential I.patch.flag q u v ∈ (I.patch.flag q).grade (k - 1) := by
  obtain ⟨d,c,t,hc,e,hs⟩ := sheet_tangent_plot (D := D) q
  obtain ⟨w,rfl⟩ := hs u
  rw [I.graphDifferential_plot hi hc e w]
  subst q
  rw [lowering_on_grade (F := I.patch.flag ∘ c) (x := t) w hv]
  exact Subtype.property _

/-- Every ordered contraction has the same representatives in flat charts
as the sum of the slot actions of the true differentiated period map. -/
theorem read_higgs_prod (hi : p.val.val ∈ I.domain) (l : List (Tg p.val.val)) (z : E₊) :
    (Cᵤ).read I p hi ((l.map (r.readingHiggs h D n p)).prod z) =
      (l.map (tensorHiggs (T₊) ∘ differential I.patch.flag p.val.val)).prod
        ((Cᵤ).read I p hi z) := by
  let A : 𝓘 := (C₊).anchor p.val
  have ha : p.val.val ∈ A.domain := (C₊).mem_anchor p.val
  exact map_ordered_higgs (ι := T₊) (A.change I ha.1 hi.1) (differential A.patch.flag p.val.val)
    (differential I.patch.flag p.val.val) (A.graphDifferential_change I ha.1 hi.1) l z

theorem read_higgs (hi : p.val.val ∈ I.domain) (u : Tg p.val.val) (z : E₊) :
    (Cᵤ).read I p hi (r.readingHiggs h D n p u z) =
      tensorHiggs (T₊) (differential I.patch.flag p.val.val u) ((Cᵤ).read I p hi z) := by
  simpa only [List.map_singleton, List.prod_singleton, Function.comp_apply] using
    I.read_higgs_prod n hi [u] z
end ResolvedPluckerChart

variable {p : OffOn D.boundary.divisor U} {k : ℤ}

theorem readingHiggs_prod_mem {z : E₊} (hz : z ∈ (Cₖ k).valueSpace p) (l : List (Tg p.val.val)) :
    (l.map (r.readingHiggs h D n p)).prod z ∈ (Cₖ (k-l.length)).valueSpace p := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  rw [I.degree_mem_iff n hi, I.read_higgs_prod n hi]
  have hv := (I.degree_mem_iff n hi k z).mp hz
  have hd : ∀ θ ∈ l.map (differential I.patch.flag p.val.val), ∀ j,
      ∀ v ∈ (I.patch.flag p.val.val).grade j, θ v ∈ (I.patch.flag p.val.val).grade (j-1) := by
    intro θ hθ
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hθ
    exact I.differential_lowers hi.1 u
  have ht := tensorHiggs_prod_mem_grade _ hd hv
  rw [List.length_map, List.map_map] at ht
  exact ht

theorem readingHiggs_mem {z : E₊} (hz : z ∈ (Cₖ k).valueSpace p) (u : Tg p.val.val) :
    r.readingHiggs h D n p u z ∈ (Cₖ (k-1)).valueSpace p := by
  simpa only [List.map_singleton,List.prod_singleton,List.length_singleton,Int.natCast_one] using
    r.readingHiggs_prod_mem h D n (k := k) hz [u]

/-- This is the actual fibre map to the next graded quotient. -/
def degreeHiggs (k : ℤ) (p : OffOn Δ U) :
    Tg p.val.val →ₗ[ℂ] ((Cₖ k).valueSpace p →ₗ[ℂ] (Cₖ (k-1)).valueSpace p) where
  toFun u := ((r.readingHiggs h D n p u).comp ((Cₖ k).valueSpace p).subtype).codRestrict _
    (fun z ↦ r.readingHiggs_mem h D n z.property u)
  map_add' u v := by ext z; simp [map_add]
  map_smul' a u := by ext z; simp [map_smul]

open private grade_below_zero from DengGraphHorizontal

theorem degreeValue_negative (hk : k < 0) (p : OffOn Δ U) : (Cₖ k).valueSpace p = ⊥ := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  rw [I.degree_mem_iff n hi, grade_eq_bot_of_neg (grade_below_zero _ rfl) hk,
    Submodule.mem_bot, ← I.readingEquiv_eq n hi] at hz
  exact (Submodule.mem_bot ℂ).mpr ((I.readingEquiv n p).injective (hz.trans (map_zero _).symm))

theorem readingHiggs_prod_zero {z : E₊} (hz : z ∈ (Cₖ k).valueSpace p) (l : List (Tg p.val.val))
    (hl : k < l.length) : (l.map (r.readingHiggs h D n p)).prod z = 0 := by
  have ht := r.readingHiggs_prod_mem h D n (k := k) hz l
  rwa [r.degreeValue_negative h D n (sub_neg.mpr hl), Submodule.mem_bot] at ht

/-- In particular this bounds the iterates on *the entire initial piece*,
not only the marked determinant line inside that piece. -/
theorem gradeReadings_higgs_zero {s : OffOn Δ U → E₊} (hs : (Cᵤ).LiftAt s p)
    (l : List (Tg p.val.val)) (hl : (p₊) < l.length) :
    (l.map (r.readingHiggs h D n p)).prod (s p) = 0 :=
  r.readingHiggs_prod_zero h D n (k := p₊) hs.mem_valueSpace l (Int.ofNat_lt.mpr hl)

end SelectedFrame.Restriction
end Positive.Active
end
