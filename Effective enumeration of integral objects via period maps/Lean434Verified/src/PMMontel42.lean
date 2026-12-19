import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel
import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Montel restriction for spaces of bounded holomorphic coordinates

These are the scalar components of bounded Čech cochains. We use the actual
plot-space holomorphy of the structure sheaf. The unit ball image itself is
compact: its ultralimits still come from unit-bounded functions upstairs.
Neither regularity of the boundary nor nonemptiness of an overlap is required.
-/
noncomputable section
open Filter Function Set Topology Metric TopologicalSpace
open OAI.NumberTheory.Transcendence.Analytic
open scoped BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Positive.CartanPerturbation

variable (X : Type*) [TopologicalSpace X] [Plots X]

/-- The scalar Banach space of bounded holomorphic functions. -/
def BH : Submodule ℂ (X →ᵇ ℂ) where
  carrier := {f | ∀ x, HolAt f x}
  zero_mem' _ := regAt_const
  add_mem' h g x := (h x).add (g x)
  smul_mem' c _ h x := (regAt_const (c := c)).mul (h x)

variable {X} {Y : Type*} [TopologicalSpace Y] [Plots Y]

/-- Continuous linear pullback along a holomorphic map. -/
def BH.pull {p : Y → X} (hp : ∀ y, HolAt p y) : BH X →L[ℂ] BH Y :=
  let t : C(Y, X) := ⟨p, continuous_iff_continuousAt.mpr fun y ↦ (hp y).continuousAt⟩
  { toFun := fun f ↦ ⟨f.val.compContinuous t, fun y ↦ (f.property (p y)).comp (hp y)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := ((BoundedContinuousFunction.continuous_compContinuous t).comp
      continuous_subtype_val).subtype_mk _ }

@[simp] theorem BH.pull_apply {p : Y → X} (hp : ∀ y, HolAt p y) (f : BH X) (y : Y) :
    (pull hp f).val y = f.val (p y) := rfl

variable [CManifold X]

theorem BH.closed : IsClosed (BH X : Set (X →ᵇ ℂ)) := by
  apply isClosed_iff_forall_filter.mpr
  intro f l hl hmem ht x
  have h : Tendsto (id : (X →ᵇ ℂ) → _) l (𝓝 f) := ht
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h
  obtain ⟨e, hx⟩ := hasDim_cdim x
  have hlim := (hu.comp e.symm).tendstoUniformlyOn (s := e.target)
  have he : AnalyticOnNhd ℂ (f ∘ e.symm) e.target := by
    refine analyticOnNhd_of_limit hlim.tendstoLocallyUniformlyOn ?_ e.open_target
    filter_upwards [le_principal_iff.mp hmem] with g hg
    intro y hy
    exact ((hg (e.symm y)).comp (e.symm_regAt hy)).analyticAt.differentiableAt.differentiableWithinAt
  apply ((holAt_of_analyticAt (he _ (e.map_source hx))).comp (e.regAt hx)).congr
  filter_upwards [e.eventually_left_inv hx] with z hz using congrArg f hz

instance BH.complete : CompleteSpace (BH X) := IsClosed.completeSpace_coe (hs := BH.closed)

/-- A uniform bound on the original chart suffices even if the new chart
has very irregular boundary. Work first with a joint limit at each point. -/
theorem BH.limit (l : Ultrafilter (BH X)) (hl : closedBall (0 : BH X) 1 ∈ l) :
    ∃ f ∈ closedBall (0 : BH X) 1, TendstoLocallyUniformlyOn (fun g : BH X ↦ ⇑g.val)
      (⇑f.val) (l : Filter (BH X)) univ := by
  let L := (l : Filter (BH X))
  let F : X → ℂ := fun x ↦ limUnder L fun g ↦ g.val x
  have hn : ∀ᶠ g in L, ∀ x : X, ‖g.val x‖ ≤ 1 := by
    filter_upwards [show closedBall (0 : BH X) 1 ∈ L from hl] with g hg x
    rw [mem_closedBall, dist_zero_right] at hg
    exact (g.val.norm_coe_le_norm x).trans hg
  have hj (x : X) : HolAt F x ∧
      Tendsto (uncurry (fun g : BH X ↦ ⇑g.val)) (L ×ˢ 𝓝 x) (𝓝 (F x)) := by
    obtain ⟨e, hx⟩ := hasDim_cdim x
    let u := fun g : BH X ↦ g.val ∘ e.symm
    have hb : ∀ᶠ p in L ×ˢ 𝓝 (e x), DifferentiableAt ℂ (u p.1) p.2 ∧ ‖u p.1 p.2‖ ≤ 1 := by
      filter_upwards [prod_mem_prod hn (e.open_target.mem_nhds (e.map_source hx))]
      rintro ⟨g,y⟩ ⟨hg,hy⟩
      exact ⟨((g.property (e.symm y)).comp (e.symm_regAt hy)).analyticAt.differentiableAt, hg _⟩
    have hc : AnalyticAt ℂ (F ∘ e.symm) (e x) := analyticAt_ultralim (l := l) (g := u) hb
    have ht : Tendsto (uncurry u) (L ×ˢ 𝓝 (e x)) (𝓝 (F (e.symm (e x)))) :=
      tendsto_ultralim (l := l) (g := u) hb
    rw [e.left_inv hx] at ht
    constructor
    · refine ((holAt_of_analyticAt hc).comp (e.regAt hx)).congr ?_
      filter_upwards [e.eventually_left_inv hx] with z hz using congrArg F hz
    · refine (ht.comp (tendsto_id.prodMap (e.continuousAt hx).tendsto)).congr' ?_
      filter_upwards [tendsto_snd.eventually (e.eventually_left_inv hx)] with p hp
      exact congrArg p.1.val hp
  have hf (x : X) : ‖F x‖ ≤ 1 := by
    have ht : Tendsto (fun g : BH X ↦ g.val x) L (𝓝 (F x)) :=
      (hj x).2.comp (tendsto_id.prodMk tendsto_const_nhds)
    exact le_of_tendsto ht.norm (hn.mono fun _ h ↦ h x)
  let f : BH X := ⟨BoundedContinuousFunction.ofNormedAddCommGroup F
    (continuous_iff_continuousAt.mpr fun x ↦ (hj x).1.continuousAt) 1 hf, fun x ↦ (hj x).1⟩
  refine ⟨f, ?_, tendstoLocallyUniformlyOn_of_joint isOpen_univ (fun x _ ↦ (hj x).2)⟩
  rw [mem_closedBall, dist_zero_right]
  exact (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)).mpr hf

/-- Compactness for relatively compact ranges, in particular the inclusion of
one overlap in the larger overlap. -/
theorem BH.compact_pull {p : Y → X} (hp : ∀ y, HolAt p y)
    {K : Set X} (hK : IsCompact K) (h : ∀ y, p y ∈ K) : IsCompactOperator (pull hp) := by
  let r := pull hp
  let D := closedBall (0 : BH X) 1
  refine ⟨r '' D, isCompact_iff_ultrafilter_le_nhds'.mpr ?_,
    mem_of_superset (closedBall_mem_nhds (0 : BH X) one_pos) (subset_preimage_image r D)⟩
  intro m hm
  let l := Ultrafilter.ofComapInfPrincipal hm
  obtain ⟨f,hf,ht⟩ := BH.limit l (Ultrafilter.ofComapInfPrincipal_mem hm)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (ht.mono (subset_univ K))
  have hc : Tendsto r (l : Filter (BH X)) (𝓝 (r f)) := by
    apply tendsto_subtype_rng.mpr
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    exact tendstoUniformlyOn_univ.mp ((hu.comp p).mono (fun y _ ↦ h y))
  refine ⟨r f, ⟨f,hf,rfl⟩, ?_⟩
  have eq : l.map r = m := Ultrafilter.ofComapInfPrincipal_eq_of_map hm
  rw [← eq, Ultrafilter.coe_map]
  exact hc

#print axioms BH.closed
#print axioms BH.compact_pull
end Positive.CartanPerturbation
