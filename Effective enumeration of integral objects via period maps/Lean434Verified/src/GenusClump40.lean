import DengRankClumping

/-! # Clumping with strict preservation of all coordinate weight orders -/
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
open Higgs.Plucker.Transverse Higgs.Plucker.RankDisk Higgs.Plucker.RankCross Higgs.Plucker.BaseGauge
namespace BoxMarking
variable {r h a} {n : ℕ} {i : Fin n} {axes : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    (m : r.BoxMarking h a φ axes ρ s)
open Higgs.Plucker.RankArbitrary
open scoped InnerProductSpace
attribute [local instance] charsFintype

open Higgs.Plucker.RankClumping
open Higgs.Plucker.RankMixed (stretch stretch_mem polynomialPart moderate_stretch cover_mem project_stretch)

open private log_rank clump_mem from DengRankClumping

/-- Choose one return time meeting both the annular tolerance and every
strict half-gap bound. Zero gaps impose no conditions. -/
private theorem ordered_orders {τ : ℝ} (hτ : 0 < τ) :
    ∃ D, ∃ c : Orders m.transition axes D,
      (∀ χ ψ : Character m.transition, ∀ i ∈ axes,
        weight (χ.val i) < weight (ψ.val i) → c.ord χ i < c.ord ψ i) ∧
      ∀ χ i, |D * weight (χ.val i) - c.ord χ i| < τ := by
  have hgap : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ χ ψ : Character m.transition, ∀ i : Fin n,
      weight (χ.val i) < weight (ψ.val i) →
      η < (weight (ψ.val i) - weight (χ.val i)) / 2 := by
    apply eventually_all.mpr; intro χ
    apply eventually_all.mpr; intro ψ
    apply eventually_all.mpr; intro i
    by_cases hlt : weight (χ.val i) < weight (ψ.val i)
    · exact ((eventually_lt_nhds (half_pos (sub_pos.mpr hlt))).filter_mono
        nhdsWithin_le_nhds).mono fun _ he _ ↦ he
    · exact Eventually.of_forall fun _ he ↦ (hlt he).elim
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hupper : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < τ :=
    (eventually_lt_nhds hτ).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,hη,hητ,hsep⟩ := (hpos.and (hupper.and hgap)).exists
  obtain ⟨D,c,he⟩ := orders_exist m.transition axes hη
  refine ⟨D,c,?_,fun χ i ↦ (he χ i).trans hητ⟩
  intro χ ψ i _ hlt
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast c.pos
  have hscale := le_mul_of_one_le_left (sub_nonneg.mpr hlt.le) hD
  suffices (c.ord χ i : ℝ) < c.ord ψ i from Nat.cast_lt.mp this
  linarith only [(abs_lt.mp (he χ i)).1, (abs_lt.mp (he ψ i)).2, hsep χ ψ i hlt, hscale]

/-- The common return time is chosen after the analytic windows are fixed,
as in `clumped_annular`, but retains the strict order of distinct weights. -/
private theorem ordered_clumped_annular (p : ℤ) :
    ∃ D, ∃ c : Orders m.transition axes D,
      (∀ χ ψ : Character m.transition, ∀ i ∈ axes,
        weight (χ.val i) < weight (ψ.val i) → c.ord χ i < c.ord ψ i) ∧
      AnnularLifts axes (upstairs m.commute c (m.gauged p)) := by
  obtain ⟨ε,J₁,hε,hJ,hread⟩ := homogeneous_window m.commute (r.markedModel h a m.u) p
    (m.rankAtCenter p)
  choose δ R hδ hR hwin using fun i : ↥axes ↦
    slice_window m.commute m.character_unit i.property p hε m.horiz
      (fun _ hz ↦ m.transition_isometry i.property hz)
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d ≤ δ i := eventually_all.mpr fun i ↦
    (eventually_lt_nhds (hδ i)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h.le
  obtain ⟨d,hd,hle⟩ := (Eventually.and (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from
    self_mem_nhdsWithin) hsmall).exists
  let γ := min 1 d
  have hγ : 0 < γ := lt_min one_pos hd
  have hγ' : γ ≤ 1 := min_le_left _ _
  have hγδ (i) : γ ≤ δ i := (min_le_right _ _).trans (hle i)
  obtain ⟨D,c,hord,he⟩ := m.ordered_orders
    (show 0 < tolerance axes γ by unfold tolerance; positivity)
  have hρ := m.hs.trans m.hsρ
  let Rbox := min 1 ρ
  have hRbox : 0 < Rbox := lt_min one_pos hρ
  let Q := m.q ∘ stretch axes D
  have hQ (z : Cn n) (hz : z ∈ logBox axes Rbox) : HAt Q z :=
    (m.horiz _ (stretch_mem c.pos hρ hz)).comp (RankMixed.stretch_analytic axes D z)
  obtain ⟨C,l,hC,hbound⟩ := hodge_logs hQ (half_pos hRbox) (half_lt_self hRbox)
    (moderate_stretch m.commute m.character_unit axes D Rbox)
  refine ⟨D,c,hord,annular_with_budget hRbox (fun y hy ↦ upstairs_columns m.commute c hy
    (m.hasColumns_fullGauge p (cover_mem c.pos hy))) ?_⟩
  intro i hi
  let j : ↥axes := ⟨i,hi⟩
  refine ⟨γ,R j,(J₁+1)*C,l,hγ,hγ',by positivity,?_⟩
  filter_upwards [hbound,m.stretched_projection_bound c.pos,self_mem_nhdsWithin]
    with y hy hj hb hx hmin
  let x := stretch axes D (logBranch axes y)
  let g := polynomialPart m.commute m.character_unit axes x
  have hxbox : x ∈ logBox axes ρ := stretch_mem c.pos hρ (logBranch_mem hb)
  obtain ⟨L,hL⟩ := hread (m.q x) (log_rank m p hxbox) hj
  refine ⟨L.comp g.toLinearMap,?_⟩
  intro w hw hd u hu v huv
  let z := stretch axes D (logBranch axes (Function.update y i w))
  let g' := polynomialPart m.commute m.character_unit axes z
  obtain ⟨hx',hd',heq⟩ := stretched_window c.pos hγ (hR j) hρ hi hx hd
  have hw' := hwin j x hxbox hx' (z i)
    (hd'.trans (mul_le_mul_of_nonneg_left (hγδ j) ((hR j).trans_le hx').le))
  have heq' : Function.update x j.val (z i) = z := heq
  dsimp only at hw'
  rw [heq'] at hw'
  obtain ⟨b,hb',hscale⟩ := clump_mem m c p hw hu
  let H₀ := budget γ (-Real.log ‖y i‖)
  have hmain := hL (m.q z) (g b) (g' b) (g u) (g v) H₀
    (fun χ ↦ residual c χ (Function.update y i w)) hw'.1 hb' (fun χ ↦ hw'.2 χ b)
    (Real.exp_pos _) (residual_bound c hγ hγ' he hi hb hmin hw hd) (hscale x) huv
  let K := C * logs axes y ^ l
  have hk : 0 ≤ K := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _)
  have hJ' : J₁ ≤ 3 * (J₁+1)^2 := by nlinarith
  calc
    ‖u‖ ≤ K * hodgeNorm (m.q x) (g u) := (hy u).2
    _ ≤ K * (J₁ * H₀^2 * (K * ‖v‖)) := mul_le_mul_of_nonneg_left (hmain.trans
      (mul_le_mul_of_nonneg_left (hy v).1 (by positivity))) hk
    _ = J₁ * K^2 * H₀^2 * ‖v‖ := by ring
    _ ≤ 3 * (J₁+1)^2 * K^2 * H₀^2 * ‖v‖ := by gcongr
    _ = _ := by unfold K H₀; ring

/-- On one strictly order-preserving cover, the upstairs limit span has
rank at most the rank of the original filtration step. -/
theorem ordered_clumped_limit (p : ℤ) :
    ∃ D, ∃ c : Orders m.transition axes D,
      (∀ χ ψ : Character m.transition, ∀ i ∈ axes,
        weight (χ.val i) < weight (ψ.val i) → c.ord χ i < c.ord ψ i) ∧
      finrank ℂ (limitSpan (𝓝[sncBox axes (min 1 ρ)] (0 : Cn n))
        (upstairs m.commute c (m.gauged p))) ≤ m.rankAtCenter p := by
  obtain ⟨D,c,hord,hAnn⟩ := m.ordered_clumped_annular p
  refine ⟨D,c,hord,?_⟩
  have hR := lt_min one_pos (m.hs.trans m.hsρ)
  rw [snc_nhds_eq_regular _ hR]
  refine (finrank_limitSpan_of_minimum ?_ ?_ hAnn.minimum).le
  · rw [← snc_nhds_eq_regular _ hR]
    filter_upwards [self_mem_nhdsWithin] with t ht using
      upstairs_columns m.commute c ht (m.hasColumns_fullGauge p (cover_mem c.pos ht))
  · rw [← snc_nhds_eq_regular _ hR]
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Submodule.finrank_map_le _ _).trans_eq (m.gauged_rank p (cover_mem c.pos ht))
end BoxMarking
end SelectedFrame.Restriction

#print axioms SelectedFrame.Restriction.BoxMarking.ordered_clumped_limit
end Positive.Active
