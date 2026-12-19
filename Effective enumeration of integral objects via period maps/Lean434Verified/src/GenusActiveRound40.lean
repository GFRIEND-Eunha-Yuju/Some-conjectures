import GenusActiveMark40
import GenusDense40
import DengRoundedGrowth

/-! # Rounding on the selected axes, on the complement of the full boundary -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
namespace Deng.RoundGauge
open MetricCocycle
variable {Y : SchFT ℂ} {D E : Set Y.X} {x : Y.ratPt} {ι : Type} [Fintype ι]

/-- One integer correction on the full open, with the order gap measured only
against the selected divisor. Equality of radii is needed only as a germ. -/
theorem rounded_at_radius (i : D ⊆ E) (hD : IsClosed D) (e : Equation D x)
    (φ : Y.ratPt → ι → ℂ) (hφ : HolAt φ x)
    (he : ∀ᶠ z in 𝓝 x, e.radius z = ∏ j, ‖φ z j‖)
    (l : Off E → ℝ) (b k : ι → ℝ) {A : ℝ} (hA : 0 < A)
    (hl : ∀ᶠ p in punct E x, 0 ≤ l p ∧
      l p ≤ A * logFrameSize (fun j ↦ -b j) k (φ p.val) ∧
      (l p)⁻¹ ≤ A * logFrameSize b k (φ p.val)) (n : ℕ) :
    let g := fun p : Off E ↦ adjust (order b n) (φ p.val)
    (∀ᶠ p in punct E x, HolAt g p ∧ g p ≠ 0) ∧
      ∀ a : Equation D x, AtRadius a (fun p ↦ ‖g p‖ * l p ^ n) := by
  have ht : Tendsto (fun p : Off E ↦ p.val) (punct E x) (away D x) :=
    (punct_val E x).mono_right (nhdsWithin_mono _ fun _ hz h ↦ hz (i h))
  have he' := (punct_nhds E x).eventually he
  let r (j : ι) (p : Off E) := ‖φ p.val j‖
  have hr (j : ι) : ∀ᶠ p in punct E x, 0 < r j p ∧ r j p ≤ ‖φ x j‖ + 1 := by
    have hj := ((continuous_apply j).continuousAt.comp hφ.continuousAt).norm
    filter_upwards [ht.eventually (e.pos hD), he',
      (punct_nhds E x).eventually (hj.tendsto.eventually_lt_const (lt_add_one _))] with p hp hq hu
    change 0 < e.radius p.val at hp
    rw [hq] at hp
    have hne := Finset.prod_ne_zero_iff.mp hp.ne' j (Finset.mem_univ j)
    exact ⟨lt_of_le_of_ne (norm_nonneg _) hne.symm,hu.le⟩
  have hne : ∀ᶠ p in punct E x, ∀ j, φ p.val j ≠ 0 :=
    eventually_all.mpr fun j ↦ (hr j).mono fun _ hp ↦ norm_pos_iff.mp hp.1
  refine ⟨?_,fun a ↦ ?_⟩
  · filter_upwards [hne,(punct_nhds E x).eventually hφ.eventually] with p hp hq
    exact ⟨(hol_adjust hq hp (order b n)).comp regAt_subtype_val,adjust_ne hp _⟩
  constructor
  · intro ε hε
    let w := fun j ↦ -((order b n j : ℝ) + n * -b j)
    have gap (j : ι) : w j < ε := by
      have h := (residue_mem b n j).1
      unfold residue at h
      unfold w; rw [mul_neg]; linarith
    obtain ⟨C,hC,h⟩ := weighted_log_prod_bound (fun j ↦ n * k j) hr gap
    obtain ⟨K,hK,hk⟩ := Equation.rpow_compare hD e a (-ε)
    refine ⟨A ^ n * (C * K),mul_pos (pow_pos hA _) (mul_pos hC hK),?_⟩
    filter_upwards [hne,hl,h,he',ht.eventually hk] with p hp hq hx heq hy
    rw [mul_assoc (A ^ n)]
    refine (power_bound hp (order b n) (fun j ↦ -b j) k n hq.1 hq.2.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_pos hA _).le
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy hC.le)
    rw [heq]
    simpa only [logFrameSize,w,neg_neg,r] using hx
  · let w := fun j ↦ -((-(order b n j) : ℤ) : ℝ) - n * b j
    have gap (j : ι) : w j < 1 := by
      simpa only [w,Int.cast_neg,neg_neg,residue] using (residue_mem b n j).2
    obtain ⟨β,C,hβ,hC,h⟩ := log_prod_subpolar (fun j ↦ n * k j) hr gap
    obtain ⟨K,hK,hk⟩ := Equation.rpow_compare hD e a (-β)
    refine ⟨β,A ^ n * (C * K),hβ,mul_pos (pow_pos hA _) (mul_pos hC hK),?_⟩
    filter_upwards [hne,hl,h,he',ht.eventually hk] with p hp hq hx heq hy
    rw [mul_inv,← norm_inv,adjust_inv,← inv_pow,mul_assoc (A ^ n)]
    refine (power_bound hp (fun j ↦ -order b n j) b k n (inv_nonneg.mpr hq.1) hq.2.2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_pos hA _).le
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy hC.le)
    rw [heq]
    simpa only [logFrameSize,w,neg_sub,sub_neg_eq_add,neg_neg,r,sub_eq_add_neg,neg_add,
      add_comm] using hx
end Deng.RoundGauge

open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open Higgs.Plucker.BaseGauge

namespace GeneralChart
open GriffithsPatch BoxMarking Deng.MetricCocycle
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.inc SheetModel.integral SheetModel.smooth SheetModel.proj
variable {r h a} {W : WindowCompletion P.O} {Y : SchFT ℂ} {π : Y ⟶ P.O} {d : ℕ}
    {D : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) d}
    {x : D.Z.ratPt} (I : r.GeneralChart h a D x)
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement
local notation "E₁" => D.μ.hom ⁻¹' W.edge
local notation "β" => restrictMap D.μ W.edge
local notation "T₁" => HolCocycle.pullAlong (baseCocycle h W) (β) (HolCocycle.hol_restrict D.μ W.edge)
local notation "A₁" => normalAxes I.n I.C.dim
local notation "O₁" => I.omittedAxes.toFinset
local notation "K₁" => (A₁) \ (O₁)
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 850000
open Deng.RoundGauge

private theorem size_on_axes {m : ℕ} (K : Finset (Fin m)) (t : Cn m)
    (α : Fin m → ℝ) (k : ℕ) :
    logFrameSize (fun j : ↥K ↦ α j.val) (fun _ ↦ (k : ℝ)) (fun j ↦ t j.val) =
      monomial K α t * logs K t ^ k := by
  simp only [logFrameSize,Real.rpow_natCast,Finset.prod_mul_distrib,Finset.prod_pow,
    monomial,logs]
  rw [← Finset.prod_coe_sort K (fun i ↦ ‖t i‖ ^ α i),
    ← Finset.prod_coe_sort K (fun i ↦ 1 + |Real.log ‖t i‖|)]

/-- Coefficients on the actual pulled-back atlas, rounded along precisely the
selected axes. The same coefficients work for every local equation of the
selected divisor, on approaches avoiding the full boundary. -/
theorem active_sheet_rounded (n : ℕ)
    (hRadius : ∃ e : Equation D.boundary.divisor x, ∀ᶠ z in 𝓝 x,
      e.radius z = ∏ i ∈ (K₁), ‖I.t z i‖) :
    ∃ (c : 𝓘 → Off (E₁) → ℂ) (l : Off (E₁) → ℝ),
      (∀ᶠ p in punct (E₁) x,
        (∀ J : 𝓘, p ∈ (T₁).domain J → HolAt (c J) p ∧ c J p ≠ 0 ∧
          l p = ‖c J p‖ * Real.sqrt (baseMetric h W J ((β) p)) ^ n) ∧
        (∀ J K : 𝓘, p ∈ (T₁).domain J → p ∈ (T₁).domain K →
          c J p * (T₁).factor J K p ^ n = c K p)) ∧
      ∀ e : Equation D.boundary.divisor x, AtRadius e l := by
  obtain ⟨e,he⟩ := hRadius
  obtain ⟨c,l,α,C,k,hC,hc⟩ := I.active_sheet_bound
  let K := K₁
  let φ := fun z : D.Z.ratPt ↦ fun j : ↥K ↦ I.t z j.val
  let b := fun j : ↥K ↦ α j.val
  let T := T₁
  have hφ : HolAt φ x := regAt_pi.mpr fun j ↦
    regAt_pi.mp ((crossing_coord D I.ι I.C).2.1 I.C.mem_patch) j.val
  have he' : ∀ᶠ z in 𝓝 x, e.radius z = ∏ j, ‖φ z j‖ := by
    filter_upwards [he] with z hz
    exact hz.trans (Finset.prod_coe_sort K (fun i ↦ ‖I.t z i‖)).symm
  have hl : ∀ᶠ p in punct (E₁) x, 0 ≤ l p ∧
      l p ≤ C * logFrameSize (fun j ↦ -b j) (fun _ ↦ (k : ℝ)) (φ p.val) ∧
      (l p)⁻¹ ≤ C * logFrameSize b (fun _ ↦ (k : ℝ)) (φ p.val) := by
    filter_upwards [hc] with p hp
    refine ⟨?_,?_,?_⟩
    · rw [(hp.1 (T.anchor p) (T.mem_anchor p)).2.2]
      exact mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    · have hu := hp.2.2.1
      rw [← size_on_axes K (I.t p.val) (-α) k] at hu
      exact hu
    · have hd := hp.2.2.2
      rw [← size_on_axes K (I.t p.val) α k] at hd
      exact hd
  obtain ⟨hg,hb⟩ := rounded_at_radius (E := E₁) D.boundary.subset D.active_snc.isClosed
    e φ hφ he' l b (fun _ ↦ (k : ℝ)) hC hl n
  let g := fun p : Off (E₁) ↦ adjust (order b n) (φ p.val)
  refine ⟨fun J p ↦ g p * c J p ^ n,fun p ↦ ‖g p‖ * l p ^ n,?_,hb⟩
  filter_upwards [hc,hg] with p hp hq
  constructor
  · intro J hJ
    obtain ⟨hj,hn,heq⟩ := hp.1 J hJ
    refine ⟨hq.1.mul (hj.pow n),mul_ne_zero hq.2 (pow_ne_zero n hn),?_⟩
    rw [heq,mul_pow,norm_mul,norm_pow,mul_assoc]
  · intro J J' hJ hJ'
    rw [mul_assoc,← mul_pow,hp.2.1 J J' hJ hJ']
end GeneralChart
end SelectedFrame.Restriction
end Positive.Active
end
