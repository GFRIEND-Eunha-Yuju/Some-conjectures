import DengGraphReadChart
import DengFilteredTransport

/-! # Local freeness of the actual graded reading sheaf away from the boundary

Compute the pairing of projected tensors by a finite sum of continuous
expressions in the flag. The pointwise Hilbert coordinates need not be
continuous: only their scalar pairing is used. Polarized changes of marking
preserve the resulting lengths, so this calculation applies to any local lift.
-/
noncomputable section
open Module Filter Topology PiTensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.GraphReadFree
open Higgs.Plucker HodgeAdapter TensorGrading GradeDet GraphReadChart

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M N : Model V} {Q : Flag M} {R : Flag N} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

/-- The Hilbert length is independent of the marking, also for mixed tensors. -/
theorem tensorHodgeNorm_transport {e : V ≃ₗ[ℂ] V} (hs : M.steps = N.steps)
    (he : Carries e Q R) (hi : ∀ u v, N.h (e u) (e v) = M.h u v) (z : 𝕋) :
    tensorHodgeNorm R (PiTensorProduct.map (fun _ : ι ↦ e.toLinearMap) z) =
      tensorHodgeNorm Q z := by
  have ht (v : V) : ‖((hodgeCoords R).toLinearMap.comp e.toLinearMap) v‖ = hodgeNorm Q v := by
    change ‖hodgeCoords R (e v)‖ = _
    rw [norm_hodgeCoords]
    simp only [hodgeNorm, hodgeSq, Flag.mass, he.graded_projection hi, hi, hs]
  rw [tensorHodgeNorm_eq, tensorHodgeNorm_eq_map Q _ ht, PiTensorProduct.map_comp,
    LinearMap.comp_apply]

/-- A pure tensor splits into a finite sum over grade choices. The index set
of the weight-k sum is fixed as the flag moves. -/
theorem proj_tprod (Q : Flag M) (k : ℤ) (v : ι → V) :
    (total ι Q).proj k (tprod ℂ v) =
      ∑ w ∈ (Fintype.piFinset (fun _ : ι ↦ M.steps)).filter (fun w ↦ k = ∑ i, w i),
        tprod ℂ (fun i ↦ Q.Q (w i) (v i)) := by
  have hd := (tprod ℂ (s := fun _ : ι ↦ V)).map_sum_finset
    (fun i (j : ℤ) ↦ Q.Q j (v i)) (fun _ ↦ M.steps)
  simp only [Q.sum_Q] at hd
  rw [hd, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  apply (total ι Q).proj_piece k (∑ i, w i)
  exact tprod_mem_tensorWeightSpace (p := id) (w := w) rfl (fun i ↦ Q.Q_mem _ _)

private theorem inner_tprod (Q : Flag M) (v w : ι → V) :
    inner ℂ (tensorHodgeCoords Q ι (tprod ℂ v)) (tensorHodgeCoords Q ι (tprod ℂ w)) =
      ∏ i, ∑ p ∈ M.steps, (sg p : ℂ) * M.form (Q.Q p (v i)) (Q.Q p (w i)) := by
  simp only [Model.form_apply]
  exact tensorHodgeCore_inner_tprod Q v w

/-- Continuity of the pairing does not require continuous choices of
orthonormal coordinates. -/
theorem continuous_inner_proj_tprod (M : Model V) (k : ℤ) (v w : ι → V) :
    Continuous (fun Q : Flag M ↦
      inner ℂ (tensorHodgeCoords Q ι ((total ι Q).proj k (tprod ℂ v)))
        (tensorHodgeCoords Q ι ((total ι Q).proj k (tprod ℂ w)))) := by
  simp only [proj_tprod, map_sum, sum_inner, inner_sum, inner_tprod]
  fun_prop

variable {X : Type} [TopologicalSpace X] {x : X} {F : X → Flag M}

private theorem cont_sum {J : Type} (s : Finset J) {f : J → X → ℂ}
    (hf : ∀ j ∈ s, ContinuousAt (f j) x) : ContinuousAt (fun y ↦ ∑ j ∈ s, f j y) x :=
  tendsto_finsetSum s hf

/-- A lift need only have continuous scalar coordinates. The statement
is independent of any topology on the algebraic tensor product. -/
theorem continuousAt_proj_inner (hF : ContinuousAt F x) (k : ℤ) {u v : X → 𝕋}
    (hu : ∀ l : Dual ℂ 𝕋, ContinuousAt (fun y ↦ l (u y)) x)
    (hv : ∀ l : Dual ℂ 𝕋, ContinuousAt (fun y ↦ l (v y)) x) :
    ContinuousAt (fun y ↦ inner ℂ
      (tensorHodgeCoords (F y) ι ((total ι (F y)).proj k (u y)))
      (tensorHodgeCoords (F y) ι ((total ι (F y)).proj k (v y)))) x := by
  let b := finBasis ℂ V
  let c := Basis.piTensorProduct (fun _ : ι ↦ b)
  have expand (z : 𝕋) : z = ∑ j, c.coord j z • tprod ℂ (fun i ↦ b (j i)) := by
    simpa only [Basis.coord_apply, c, Basis.piTensorProduct_apply] using (c.sum_repr z).symm
  conv =>
    arg 1
    ext y
    rw [expand (u y), expand (v y)]
  simp only [map_sum, map_smul, sum_inner, inner_sum]
  simp only [inner_smul_left, inner_smul_right]
  apply cont_sum
  intro j _
  apply cont_sum
  intro i _
  exact (hv (c.coord j)).mul ((Complex.continuous_conj.continuousAt.comp (hu (c.coord i))).mul
    ((continuous_inner_proj_tprod M k (fun l ↦ b (i l)) (fun l ↦ b (j l))).continuousAt.comp hF))

/-- Continuity of the projected Hodge length, not just a majorant by the
full length of a representative. -/
theorem continuousAt_proj_norm (hF : ContinuousAt F x) (k : ℤ) {u : X → 𝕋}
    (hu : ∀ l : Dual ℂ 𝕋, ContinuousAt (fun y ↦ l (u y)) x) :
    ContinuousAt (fun y ↦ tensorHodgeNorm (F y) ((total ι (F y)).proj k (u y))) x := by
  have hc := continuousAt_proj_inner hF k hu hu
  refine (Complex.continuous_re.continuousAt.comp hc).sqrt.congr ?_
  filter_upwards with y
  change Real.sqrt (((tensorHodgeCore (F y) ι).inner _ _).re) = _
  rw [← tensorHodgeNorm_sq_eq_re_inner, Real.sqrt_sq (show 0 ≤ tensorHodgeNorm _ _ from norm_nonneg _)]

end Positive.Active.Deng.GraphReadFree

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
local notation "E₊" => Flat (σ₊) E₀

variable {U : Set D.Z.ratPt}
local notation "Cᵤ" => r.gradeReadings h D n U

open Deng.GraphReadFree

/-- Compute the pointwise length in any marking through the point, instead of
the possibly discontinuous marking chosen by `anchor`. -/
theorem gradeReadings_metric_read (p : OffOn Δ U) (I : 𝓘) (hi : p.val.val ∈ I.domain)
    (z : E₊) :
    tensorHodgeNorm (I.patch.flag p.val.val) ((Cᵤ).read I p hi z) = ‖(Cᵤ).metric p z‖ := by
  let K : 𝓘 := (C₊).anchor p.val
  have hk : p.val.val ∈ K.domain := (C₊).mem_anchor p.val
  exact tensorHodgeNorm_transport (K.steps_eq.trans I.steps_eq.symm)
    (K.preserves I hk.1 hi.1).1 (K.preserves I hk.1 hi.1).2 z

/-- Every filtered lift has continuous projected Hodge length at its centre,
without any growth assumption on the section. -/
theorem gradeReadings_continuousAt_norm (p : OffOn Δ U) {s : OffOn Δ U → E₊}
    (hs : (Cᵤ).LiftAt s p) : ContinuousAt (fun q ↦ ‖(Cᵤ).metric q (s q)‖) p := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  obtain ⟨v, hv, he⟩ := hs I hi
  have hc : ContinuousAt (fun q : OffOn Δ U ↦ I.patch.flag q.val.val) p :=
    (I.patch.hol hi.1).continuousAt.comp (f := fun q : OffOn Δ U ↦ q.val.val) (hol_val_val p).continuousAt
  refine (continuousAt_proj_norm hc (p₊) (u := v) (fun l ↦ (hv l).continuousAt)).congr ?_
  filter_upwards [he, (hol_val_val p).continuousAt.eventually
    (I.open_domain.eventually_mem hi)] with q hq hqi
  change tensorHodgeNorm (I.patch.flag q.val.val) ((Cᵤ).proj I q (v q)) = _
  rw [(hq hqi).2]
  exact r.gradeReadings_metric_read h D n q I hqi (s q)

theorem gradeReadings_metric_bounded (p : OffOn Δ U) {s : OffOn Δ U → E₊}
    (hs : (Cᵤ).LiftAt s p) : ∃ B : ℝ, ∀ᶠ q in 𝓝 p, ‖(Cᵤ).metric q (s q)‖ ≤ B := by
  have hc := r.gradeReadings_continuousAt_norm h D n p hs
  refine ⟨‖(Cᵤ).metric p (s p)‖ + 1, ?_⟩
  exact (hc.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ hq ↦ hq.le

/-- Off the boundary the metric estimate imposes no extra condition on a
locally liftable section. -/
theorem gradeReadings_weight_iff_lift_off (p : OffOn Δ U) (s : OffOn Δ U → E₊) :
    (Cᵤ).Weight s p.val.val ↔ ∀ᶠ q in 𝓝 p, (Cᵤ).LiftAt s q := by
  constructor
  · intro hs
    rw [← FilteredReadings.punctOn_eq_nhds_off]
    exact hs.1
  · intro hs
    exact FilteredReadings.weight_of_bounded_off D.active_snc.isClosed hs
      (r.gradeReadings_metric_bounded h D n p hs.self_of_nhds)

/-- On the interior of the chosen open set away from the divisor, the
analytic sheaf of zero-weight graded readings is locally free of finite rank. -/
theorem gradeReadings_freeAt (p : OffOn Δ U) (hU : U ∈ 𝓝 p.val.val) :
    ∃ d : ℕ, (Cᵤ).toMod.FreeAt p.val.val (Fin d) := by
  obtain ⟨d, A, L, hchart⟩ := r.gradeReadings_chart h D n p
  refine ⟨d, (Cᵤ).freeAt_of_chart p D.active_snc.isClosed hU A L hchart ?_⟩
  intro i
  apply r.gradeReadings_metric_bounded h D n p
  exact (hchart.self_of_nhds.2.2.2.2 (fun _ ↦ Pi.basisFun ℂ (Fin d) i)).mpr fun _ ↦ regAt_const

/-- No neighbourhood hypothesis is needed for the sheaf on the entire model. -/
theorem gradeReadings_freeAt_off (y : D.Z.ratPt) (hy : y.val.support ∉ Δ) :
    ∃ d : ℕ, (r.gradeReadings h D n Set.univ).toMod.FreeAt y (Fin d) :=
  r.gradeReadings_freeAt h D n (U := Set.univ) ⟨⟨y,hy⟩, Set.mem_univ _⟩ Filter.univ_mem

end SelectedFrame.Restriction
end Positive.Active
end
