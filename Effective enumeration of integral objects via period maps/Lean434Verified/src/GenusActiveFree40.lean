import GenusActiveRadius40
import GenusFreeCrossExtra40
/-! # Forward estimates with the selected equation and local freeness at mixed crossings -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
open Higgs.Plucker Deng.GradeDet
set_option autoImplicit false
set_option maxRecDepth 4096

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
open private reweight component_reweight from DengLimitRank
open private slow_logs_on_box GeneralChart.tendsto_box from DengBoundaryMetricFrame
open private punctured_near radius_near from DengFilteredBoundaryBasis
attribute [local instance] charsFintype WindowCompletion.inc SheetModel.smooth SheetModel.integral
  SheetModel.proj
open Higgs.Plucker.BaseGauge
namespace BoxMarking
variable {r h} {k : ℕ} {a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)} {n : ℕ} {A O : Finset (Fin n)}
    {ρ s : ℝ} {φ : Cn n → P.O.ratPt} (m : r.BoxMarking h a φ A ρ s)

/-- No hypothesis on the spectrum of the visible monodromy. The primary
weights are kept through the norm comparison and only then bounded above. -/
theorem active_gauge_upper (sub : O ⊆ A) (hid : ∀ i ∈ O, m.transition i = 1) :
    ∃ (L : ℝ) (d : ℕ), 0 < L ∧ ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∀ v,
      hodgeNorm (m.q (logBranch A t)) (m.gaugeAt (logBranch A t) v) ≤
        L * logs (A \ O) t ^ d * ‖v‖ := by
  obtain ⟨D,e,hD,hd⟩ := m.active_hodge_logs sub hid
  obtain ⟨_,J,_,hJ,hj⟩ := weightedSize_bounds m.commute A ρ
  refine ⟨D * J,e,mul_pos hD hJ,?_⟩
  filter_upwards [hd,self_mem_nhdsWithin] with t ht hbox v
  let S := reweight m.commute m.character_unit A t
  have hsum : ‖S v‖ ≤ weightedSize m.commute A t v := by
    refine (congrArg norm (sum_components m.commute (S v)).symm).le.trans
      ((norm_sum_le _ _).trans ?_)
    apply Finset.sum_le_sum
    intro χ _
    rw [Submodule.norm_coe,show component m.commute χ (S v) = _ from
      component_reweight m.commute m.character_unit χ t v,norm_smul,
      scalar_norm χ.val (fun i hi ↦ (hbox i).2 hi)]
  have hsub : t ∈ sncSubbox A ρ := fun i ↦ ⟨(hbox i).1.le,(hbox i).2⟩
  have h := (ht (S v)).1
  let g := logPart m.commute m.character_unit A t
  change hodgeNorm (m.q (logBranch A t)) (g (g.symm (m.gaugeAt (logBranch A t) v))) ≤ _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (hsum.trans (hj t hsub v).2)
    (mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) e))).trans_eq ?_)
  ring
end BoxMarking

variable {Z : WindowCompletion P.O} {U : SchFT ℂ} {π : U ⟶ P.O} {d₀ : ℕ}
    (D : SheetModel π Z.j (AtlasArc F.B F.C.covering F.C.laws Z.j) d₀)
local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D
open Higgs.Plucker.BaseGauge
variable (x : D.Z.ratPt)
local notation "Aₓ" => normalAxes (GeneralChart.n (I₀ x)) (CrossingChart.dim (GeneralChart.C (I₀ x)))
local notation "zₓ" => fun y ↦ logBranch (Aₓ) (GeneralChart.t (I₀ x) y)
open Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
local notation "aₓ" => (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn k₀ ≃ₗ[ℂ] E₀)
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "E₁" => chartSpace G b F.A F.q F.i₀
local notation "Δₐ" => D.boundary.divisor
local notation "eF" => r.boxToFlat h D x
local notation "ℓₓ" => r.boundaryRank h D x
local notation "Sₓ" => r.boundarySteps h D x


set_option maxHeartbeats 4200000
local notation "Qₓ" => r.boundaryFlag h D x
local notation "eₓ" => r.boundaryColumn h D x
local notation "vₓ" => r.boundaryTensorColumn h D x
local notation "Jₓ" => r.boundaryWords h D x
variable (W : Set D.Z.ratPt)
variable (n : ℕ) (d : ℤ)
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h
local notation "T₊" => Factors n (w₊) (u₊)
local notation "J₊" => r.boundaryWords h D x (T₊) d
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "bₓ" => r.boundaryReading h D x W n d
local notation "incₐ" => onActive D W
local notation "Lₓ" => r.boundaryStore h D x W n
local notation "E₊" => Flat (sizeAt n (w₊) (u₊)) E₁
local notation "Oₓ" => Set.toFinset (GeneralChart.omittedAxes (I₀ x))
local notation "Kₓ" => (Aₓ) \ (Oₓ)

/-- All projected columns have slow growth for the *active* equation, on
approach through the original full complement. The filters are not equal. -/
theorem boundaryColumn_slow_active (p : ℤ) (i : Fin (ℓₓ p)) :
    ∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z, Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
      (fun q ↦ hodgeNorm (Qₓ q.val.val) (eₓ p i q.val.val)) := by
  let I := I₀ x
  let C := r.boundaryLift h D x p
  have sub : (Oₓ) ⊆ (Aₓ) := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := Set.mem_toFinset.mp hj
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  have hid : ∀ j ∈ (Oₓ), I.m.transition j = 1 := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := Set.mem_toFinset.mp hj
    exact I.omitted_transition u hu
  obtain ⟨L,d,hL,hb⟩ := I.m.active_gauge_upper sub hid
  obtain ⟨b,he⟩ := I.active_equation (r.generalLogData h D x)
  have hbound := (GeneralChart.tendsto_box I W).eventually hb
  filter_upwards [radius_near b,he.eventually_nhds,punctured_near hbound,
    I.C.open_patch.eventually_mem I.C.mem_patch,C.A.op.eventually_mem C.mem] with z hz hez hbz hp hc a
  obtain ⟨b',hb'⟩ := hz
  have hn := (punct_nhds Δ z).comp (punctOn_val Δ z W)
  have ha : Tendsto (fun q : OffOn Δ W ↦ q.val.val) (punctOn Δ z W) (away Δₐ z) :=
    (punct_val Δₐ z).comp ((punctOn_val Δₐ z W).comp (punctOn_forget D.active_subset_w z W))
  rw [Slow.equation_iff_of_tendsto ha D.active_snc.isClosed a b',hb']
  have ht : ∀ᶠ q in punctOn Δ z W, I.t q.val.val ∈ sncBox (Kₓ) I.C.radius := by
    filter_upwards [hn.eventually (I.C.open_patch.eventually_mem hp)] with q hq j
    have ht := (I.at_off hq q.val.property).1 j
    exact ⟨ht.1,fun hj ↦ ht.2 (Finset.mem_sdiff.mp hj).1⟩
  let K := fun q : OffOn Δ W ↦ L * logs (Kₓ) (I.t q.val.val) ^ d
  have hk : Slow (punctOn Δ z W) (fun q ↦ b.radius q.val.val) K := by
    intro ε hε
    obtain ⟨A,hA,ha⟩ := slow_logs_on_box (t := fun q : OffOn Δ W ↦ I.t q.val.val) ht hL d ε hε
    refine ⟨A,hA,?_⟩
    filter_upwards [hn.eventually hez,ha] with q hq haq
    simp only [Function.comp_apply] at hq
    rw [hq]
    exact haq
  have hv := (C.vec_hol i hc hp).continuousAt.norm.tendsto.eventually_lt_const (lt_add_one _)
  apply (hk.bounded_mul (b := fun q ↦ ‖C.vec i q.val.val‖) (B := ‖C.vec i z‖ + 1)
    (by positivity) ((hn.eventually hv).mono fun _ h' ↦ h'.le) (Eventually.of_forall fun _ ↦
      mul_nonneg hL.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) d))).mono
  filter_upwards [hbz] with q hq
  rw [mul_comm]
  exact (hodgeNorm_projection _ _ _).trans (hq _)

theorem boundaryReading_slow_active (j : J₊) :
    ∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z, Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
      (fun q ↦ ‖(Cᵈ).metric (incₐ q) (bₓ j (incₐ q))‖) := by
  filter_upwards [(I₀ x).C.open_patch.eventually_mem (I₀ x).C.mem_patch,
    eventually_all.mpr fun i : T₊ ↦ r.boundaryColumn_slow_active h D x W (j.val i).1.val (j.val i).2]
    with z hz hs a
  have ht := punctOn_val Δ z W
  have hp := (punctOn_forget D.active_subset_w z W).eventually ((punctOn_val Δₐ z W).eventually ((punct_val Δₐ z).eventually (a.pos D.active_snc.isClosed)))
  have ha : ContinuousAt a.radius z := a.holAt_evalFn.continuousAt.norm
  have hu := ha.tendsto.eventually_lt_const (lt_add_one _)
  refine (Slow.fintype_prod (f := fun (i : T₊) q ↦ hodgeNorm (Qₓ q.val.val)
    (eₓ (j.val i).1.val (j.val i).2 q.val.val)) hp (B := a.radius z + 1)
    (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
    (ht.eventually ((punct_nhds Δ z).eventually (hu.mono fun _ h' ↦ h'.le)))
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun i ↦ hs i a)).mono ?_
  filter_upwards [ht.eventually ((punct_nhds Δ z).eventually ((I₀ x).C.open_patch.eventually_mem hz))]
    with q hq
  rw [boundaryReading, r.boundaryStore_metric h D x W n d (q := incₐ q) q.val.property hq,
    boundaryTensorColumn, tensorHodgeNorm_tprod]
  exact le_rfl

/-- A mixed point is allowed: no separation of the two sets of axes or
assumption on the codimension of their intersection is made. -/
theorem degreeReadings_vbAt_meridians (hw : IsOpen W) (hx : x ∈ W)
    (hm : r.BoundaryMeridians h D x) : (Cᵈ).toMod.VBAt x := by
  by_contra fail
  obtain ⟨j,hj⟩ := (r.degreeReadings_not_vbAt_obstruction h D x W n d hw hx fail).resolve_left
    (not_not.mpr hm)
  exact hj (r.boundaryReading_slow_active h D x W n d j)

#print axioms BoxMarking.active_gauge_upper
#print axioms boundaryColumn_slow_active
#print axioms boundaryReading_slow_active
#print axioms degreeReadings_vbAt_meridians
end SelectedFrame.Restriction
end Positive.Active
end
