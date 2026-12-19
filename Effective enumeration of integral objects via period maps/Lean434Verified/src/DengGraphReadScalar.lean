import DengGraphWeightStalk

/-! # Scalar recovery for the actual graded readings

A moving linear test is obtained by subtracting a graph column of the next
step before reading each *central* grade. Its tensor power carries the moving
filtration into the central one and is the identity at the centre. A single
central functional then recovers the multiplier as a quotient of holomorphic
functions. No holomorphy of the moving Hodge projections is used.
-/

noncomputable section
open Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.GraphReadScalar
open Higgs.Plucker HodgeAdapter TensorGrading PiTensorProduct

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q : Flag M} {k : ℤ}

/-- The summand at `i` annihilates the moving step `i+1`. Only the graph varies. -/
def back (B Q : Flag M) : Module.End ℂ V :=
  ∑ i ∈ M.steps, (B.Q i).toLinearMap.comp
    (LinearMap.id - (B.graph Q (i+1)).toLinearMap.comp (B.P (i+1)).toLinearMap)

theorem back_apply (B Q : Flag M) (v : V) :
    back B Q v = ∑ i ∈ M.steps, B.Q i (v - B.graph Q (i+1) (B.P (i+1) v)) := by
  rw [back, LinearMap.sum_apply]; rfl

theorem back_self (B : Flag M) : back B B = LinearMap.id := by
  ext v
  rw [back_apply, LinearMap.id_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (B.sum_Q v)
  have ht := B.graph_mem B (i+1) (B.P (i+1) v)
  rw [map_sub, (projected_zero_iff B (B.pos.anti (show i ≤ i+1 by omega) ht)).mpr ht,
    sub_zero]

theorem back_mem (hb : Q ∈ B.hood) {v : V} (hv : v ∈ Q.fil k) : back B Q v ∈ B.fil k := by
  rw [back_apply]
  apply Submodule.sum_mem
  intro i _
  rcases le_or_gt k i with h | h
  · exact B.pos.anti h (B.Q_mem i _).1
  have ht : v ∈ Q.fil (i+1) := Q.pos.anti (by omega) hv
  have he : B.graph Q (i+1) (B.P (i+1) v) = v :=
    congrArg (fun w : Q.fil (i+1) ↦ (w : V))
      ((graphEquiv hb (i+1)).apply_symm_apply ⟨v, ht⟩)
  rw [he, sub_self, map_zero]
  exact zero_mem _

theorem hol_back (hb : Q ∈ B.hood) (v : V) (a : Dual ℂ V) :
    HolAt (fun R ↦ a (back B R v)) Q := by
  simp only [back_apply, map_sum, map_sub]
  apply RegAt.sum
  intro i _
  exact regAt_const.sub (GradeDet.hol_graph_fil hb (p := i+1)
    ⟨B.P (i+1) v, B.P_mem (i+1) v⟩ (a.comp (B.Q i).toLinearMap))

variable {ι : Type} [Fintype ι]
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

def tensorBack (ι : Type) (B Q : Flag M) :
    Module.End ℂ (PiTensorProduct ℂ (fun _ : ι ↦ V)) :=
  PiTensorProduct.map (fun _ : ι ↦ back B Q)

theorem tensorBack_self (ι : Type) (B : Flag M) : tensorBack ι B B = LinearMap.id := by
  simp only [tensorBack, back_self, PiTensorProduct.map_id]

/-- Preservation of every convolution step, including on an empty set of factors. -/
theorem tensorBack_mem (hb : Q ∈ B.hood) {v : 𝕋}
    (hv : v ∈ (tensorHodgeGrading ι (grading Q)).step k) :
    tensorBack ι B Q v ∈ (tensorHodgeGrading ι (grading B)).step k := by
  suffices h : (tensorHodgeGrading ι (grading Q)).step k ≤
      ((tensorHodgeGrading ι (grading B)).step k).comap (tensorBack ι B Q) from h hv
  rw [tensorHodgeGrading_step, tensorHodgeGrading_step, grading_step, grading_step]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, x, hw, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, tensorBack, PiTensorProduct.map_tprod]
  exact Submodule.subset_span ⟨w, fun i ↦ back B Q (x i), hw, fun i ↦ back_mem hb (hx i), rfl⟩

variable {X : Type} [TopologicalSpace X] [Plots X] {x : X} {F : X → Flag M}

/-- In fixed tensor coordinates the test matrix has entries that are products
of scalar graph probes. The vector being tested may itself vary. -/
theorem hol_tensorBack (hF : HolAt F x) (hb : F x ∈ B.hood) {u : X → 𝕋}
    (hu : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u y)) x) (l : Dual ℂ 𝕋) :
    HolAt (fun y ↦ l (tensorBack ι B (F y) (u y))) x := by
  classical
  let b := finBasis ℂ V
  let c := Basis.piTensorProduct (fun _ : ι ↦ b)
  have entry (j : ι → Fin (finrank ℂ V)) (y : X) :
      l (tensorBack ι B (F y) (c j)) =
        ∑ d : ι → Fin (finrank ℂ V),
          (∏ i, b.repr (back B (F y) (b (j i))) (d i)) * l (c d) := by
    rw [tensorBack, show c j = tprod ℂ (fun i ↦ b (j i)) from
      Basis.piTensorProduct_apply (fun _ : ι ↦ b) j, PiTensorProduct.map_tprod]
    conv_lhs => rw [← c.sum_repr (tprod ℂ (fun i ↦ back B (F y) (b (j i))))]
    simp only [map_sum, map_smul, smul_eq_mul, c, Basis.piTensorProduct_repr_tprod_apply]
  have expand (y : X) : l (tensorBack ι B (F y) (u y)) =
      ∑ j : ι → Fin (finrank ℂ V), c.repr (u y) j * l (tensorBack ι B (F y) (c j)) := by
    conv_lhs => rw [← c.sum_repr (u y)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [expand, entry]
  apply RegAt.sum
  intro j _
  refine RegAt.mul (hu (c.coord j)) ?_
  apply RegAt.sum
  intro d _
  apply RegAt.mul _ regAt_const
  apply RegAt.prod
  exact fun i _ ↦ (hol_back hb (b (j i)) (b.coord (d i))).comp hF

/-- The projection kernel on the filtration step is exactly the next step. -/
theorem proj_zero_iff {E : Type} [AddCommGroup E] [Module ℂ E] (D : HodgeGrading ℂ E)
    {z : E} (hz : z ∈ D.step k) : D.proj k z = 0 ↔ z ∈ D.step (k+1) := by
  refine ⟨fun h ↦ ?_, D.proj_below (by omega)⟩
  have hle : D.step k ≤ (D.step (k+1)).comap (LinearMap.id - D.proj k) := by
    refine iSup₂_le fun j hj v hv ↦ ?_
    change v - D.proj k v ∈ D.step (k+1)
    rw [D.proj_piece k j v hv]
    split
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact D.piece_le_step (by omega) hv
  have hm : z - D.proj k z ∈ D.step (k+1) := hle hz
  rwa [h, sub_zero] at hm

/-- Recover a scalar from two weakly holomorphic filtered lifts. The two
moving projections occur only in the pointwise hypotheses. -/
theorem hol_scalar_of_tensor_lifts (hF : HolAt F x) (k : ℤ) {u v : X → 𝕋} (a : X → ℂ)
    (hu : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u y)) x)
    (hv : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (v y)) x)
    (hne : (tensorHodgeGrading ι (grading (F x))).proj k (v x) ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, u y ∈ (tensorHodgeGrading ι (grading (F y))).step k ∧
      v y ∈ (tensorHodgeGrading ι (grading (F y))).step k ∧
      (tensorHodgeGrading ι (grading (F y))).proj k (u y) =
        a y • (tensorHodgeGrading ι (grading (F y))).proj k (v y)) : HolAt a x := by
  classical
  let T (y : X) := tensorHodgeGrading ι (grading (F y))
  let K (y : X) := tensorBack ι (F x) (F y)
  obtain ⟨l, hl⟩ := not_forall.mp (mt
    (Module.forall_dual_apply_eq_zero_iff ℂ ((T x).proj k (v x))).mp hne)
  let L := l.comp ((T x).proj k)
  have hf := hol_tensorBack hF (F x).mem_hood hu L
  have hg := hol_tensorBack hF (F x).mem_hood hv L
  have hg0 : L (K x (v x)) ≠ 0 := by
    rw [show K x = LinearMap.id from tensorBack_self ι (F x), LinearMap.id_apply]
    exact hl
  refine (hf.div hg hg0).congr ?_
  filter_upwards [he, hg.continuousAt.eventually_ne hg0,
    hF.continuousAt.eventually ((F x).open_hood.eventually_mem (F x).mem_hood)] with y hy hgy hB
  obtain ⟨huy, hvy, hxy⟩ := hy
  have hm : u y - a y • v y ∈ (T y).step (k+1) := by
    have ht := ((T y).step k).sub_mem huy (((T y).step k).smul_mem (a y) hvy)
    apply (proj_zero_iff (T y) ht).mp
    rw [map_sub, map_smul, hxy, sub_self]
  have hz : (T x).proj k (K y (u y - a y • v y)) = 0 :=
    (T x).proj_below (show k < k+1 by omega) (tensorBack_mem hB hm)
  have hlz : L (K y (u y - a y • v y)) = 0 := (congrArg l hz).trans (map_zero l)
  rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul] at hlz
  exact (div_eq_iff hgy).mpr (sub_eq_zero.mp hlz)

#print axioms hol_tensorBack
#print axioms hol_scalar_of_tensor_lifts
end Positive.Active.Deng.GraphReadScalar

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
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

variable {U : Set D.Z.ratPt}
local notation "Cᵤ" => r.gradeReadings h D n U

/-- A nonzero liftable reading detects holomorphic scalar multiples, without
any openness condition on `U` or any metric growth hypothesis. -/
theorem gradeReadings_scalar_hol (p : OffOn Δ U) {s : OffOn Δ U → E₊}
    (hs : (Cᵤ).LiftAt s p) (hne : s p ≠ 0) (a : OffOn Δ U → ℂ)
    (ha : (Cᵤ).LiftAt (fun q ↦ a q • s q) p) : HolAt a p := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  obtain ⟨u, hu, hu'⟩ := ha I hi
  obtain ⟨v, hv, hv'⟩ := hs I hi
  have he : (Cᵤ).read I p hi (s p) ≠ 0 := by
    let e := PiTensorProduct.congr (fun _ : T₊ ↦ I.change I hi.1 hi.1)
    exact fun hz ↦ hne (e.injective (hz.trans (map_zero e).symm))
  refine GraphReadScalar.hol_scalar_of_tensor_lifts (ι := T₊)
    (F := fun q : OffOn Δ U ↦ I.patch.flag q.val.val) (x := p)
    ((I.patch.hol hi.1).comp (f := fun q : OffOn Δ U ↦ q.val.val) (x := p) (hol_val_val p))
    (p₊) (u := u) (v := v) a hu hv ?_ ?_
  · exact ((hv'.self_of_nhds hi).2.trans_ne he)
  filter_upwards [hu', hv', (hol_val_val p).continuousAt.eventually
    (I.open_domain.eventually_mem hi)] with q huq hvq hq
  refine ⟨(huq hq).1, (hvq hq).1, ?_⟩
  exact (huq hq).2.trans ((map_smul ((Cᵤ).read I q hq) (a q) (s q)).trans
    (congrArg (fun z : E₊ ↦ a q • z) (hvq hq).2.symm))

/-- Scalar recovery on the positive determinant line power in a genuine sheet model. -/
theorem gradeReading_scalar_hol (p : OffOn Δ U) (v : (HolSheaf Ω).Rawˣ)
    (hv : ((P₊) ^ n).RegAt p.val v) (a : OffOn Δ U → ℂ)
    (ha : (Cᵤ).LiftAt (fun q ↦ a q • r.gradeReading h D n U v.val q) p) : HolAt a p :=
  r.gradeReadings_scalar_hol h D n p (r.gradeReading_lift h D n p (s := v.val) hv)
    (r.gradeReading_ne h D n p v) a ha

#print axioms gradeReadings_scalar_hol
#print axioms gradeReading_scalar_hol
end SelectedFrame.Restriction
end Positive.Active
end
