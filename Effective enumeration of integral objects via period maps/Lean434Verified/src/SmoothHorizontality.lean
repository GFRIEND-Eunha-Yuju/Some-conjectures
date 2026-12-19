import HorizontalExtension
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Smooth tests of the period lift on a singular chart (§4.1)

The input on a dense open is a first-order test of the positive flag coordinates
along submersions to smooth coordinates. Local horizontal lifts, the inverse of
the smooth coordinate map, and a local finite cover of the test are derived.
Only the closure of the inverse image of the dense open is used upstairs.
-/

noncomputable section
open Filter Topology Set Function
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive.HorizontalDescent Positive.HorizontalExtension

namespace Positive.SmoothHorizontality

variable {A V S D W E : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Model V} {F : A → Flag M} {X : Set A}

/-- At a smooth point `x`, `c` separates nearby points of `X`. The analytic
parametrization `r` has surjective differential in these coordinates. The period
differential is tested only on vectors of the corresponding filtration step. -/
def SubmersiveGriffithsAt (S D : Type) [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup D] [NormedSpace ℂ D] (F : A → Flag M) (X : Set A) (x : A) : Prop :=
  ∃ (c : A → S) (r : D → A) (a : D), AnalyticWithinAt ℂ c X x ∧
    (∃ t ∈ 𝓝[X] x, InjOn c t) ∧ r a = x ∧ AnalyticAt ℂ r a ∧ (∀ᶠ z in 𝓝 a, r z ∈ X) ∧
    Surjective (fderiv ℂ (c ∘ r) a) ∧
    ∀ u : D, ∀ i : M.steps, ∀ v ∈ (F x).fil i,
      fderiv ℂ (fun z ↦ (F x).chart (F (r z))) a u i v ∈ (F x).fil (i.val - 1)

/-- The finite tangent test produces the rank bound and explicit lifts at every
integer step. Outside the flag chart the filtration is constant. -/
private theorem of_chart_differential {G : D → Flag M} {a : D} (hc : ContinuousAt G a)
    (ha : AnalyticAt ℂ (fun z ↦ (G a).chart (G z)) a)
    (hd : ∀ u : D, ∀ i : M.steps, ∀ v ∈ (G a).fil i,
      fderiv ℂ (fun z ↦ (G a).chart (G z)) a u i v ∈ (G a).fil (i.val - 1)) :
    Horizontal (fun z ↦ (G z).fil) a where
  rank p := by
    obtain ⟨R, hR, hr⟩ := projectedAt_of_chart (hc.eventually (G a).hood_mem_nhds) ha p
    exact (HodgeAdapter.rank_germ hR.continuousAt hr).mono fun _ h ↦ h.le
  lift p v hv := by
    by_cases hi : p ∈ M.steps
    · let i : M.steps := ⟨p, hi⟩
      let L : (M.steps → V →L[ℂ] V) →L[ℂ] V :=
        (ContinuousLinearMap.apply ℂ V v).comp (ContinuousLinearMap.proj i)
      let g := fun z ↦ (G a).chart (G z)
      refine ⟨L ∘ g, ⟨(L.analyticAt _).comp ha,
        Eventually.of_forall fun z ↦ (G a).graph_mem (G z) p v⟩,
        Flag.graph_eq (G a).mem_hood hv, fun u ↦ ?_⟩
      rw [fderiv_comp _ L.differentiableAt ha.differentiableAt, L.fderiv]
      exact hd u i v hv
    · refine ⟨fun _ ↦ v, ⟨analyticAt_const, Eventually.of_forall fun z ↦ ?_⟩, rfl, fun u ↦ ?_⟩
      · rwa [Flag.outside (G z) (G a) hi]
      · simp

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ S]

/-- Submersivity produces a local section. Local injectivity of the coordinate
map identifies the composite with the identity as a germ on `X`. -/
private theorem smooth_charts (hF : HolomorphicOn F X) {B : Set A}
    (hB : ∀ x ∈ B, SubmersiveGriffithsAt S D F X x) : SmoothCharts S F X B := by
  intro x hx
  obtain ⟨c, r, a, hc, ⟨t, ht, hi⟩, rfl, hr, hm, hd, hg⟩ := hB x hx
  obtain ⟨s, hs, ho, ha⟩ := mem_nhds_iff.mp (hr.eventually_analyticAt.and hm)
  have hm' : MapsTo r s X := fun _ hz ↦ (hs hz).2
  obtain ⟨h₁, h₂⟩ := hF.pullback ho (fun _ hz ↦ (hs hz).1) hm' ha
  have hh := of_chart_differential (G := F ∘ r) h₁ h₂ hg
  have hp : AnalyticAt ℂ (c ∘ r) a := by
    obtain ⟨p, h⟩ := hc.comp hr.analyticWithinAt hm'
    exact ⟨p, (hasFPowerSeriesWithinAt_iff_of_nhds _ _ (ho.mem_nhds ha)).mp h⟩
  obtain ⟨σ, hσ, he, hsec⟩ := analytic_section_of_submersion hp hd
  have hh' : Horizontal (fun z ↦ (F (r z)).fil) (σ ((c ∘ r) a)) := by rwa [he]
  refine ⟨c, r ∘ σ, hc, ?_, hh'.comp hσ⟩
  have hrt : Tendsto r (𝓝 a) (𝓝[X] (r a)) := tendsto_nhdsWithin_iff.mpr ⟨hr.continuousAt, hm⟩
  have hσt : Tendsto σ (𝓝 (c (r a))) (𝓝 a) := by
    have h : Tendsto σ (𝓝 ((c ∘ r) a)) (𝓝 (σ ((c ∘ r) a))) := hσ.continuousAt
    rwa [he] at h
  filter_upwards [ht, (hrt.comp (hσt.comp hc.continuousWithinAt)) ht,
    hc.continuousWithinAt.eventually hsec] with z hzt hz heq
  exact hi hz hzt heq

variable {Y : Type*} [TopologicalSpace Y] {ρ : Y → X} {U : Set X}

omit [FiniteDimensional ℂ S] in
/-- Every point of the closure of the good part admits a whole horizontal
coordinate ball. An open piece suffices for analytic continuation on this ball,
even if the inverse image of `U` is not dense in the resolution. -/
private theorem resolution_ball (hF : HolomorphicOn F X)
    (hB : SmoothCharts S F X (Subtype.val '' U)) (ho : IsOpen U) (hρ : Continuous ρ)
    {y : Y} (hy : y ∈ closure (ρ ⁻¹' U)) (e : OpenPartialHomeomorph Y W) (he : y ∈ e.source)
    (ha : AnalyticAt ℂ (fun w ↦ (ρ (e.symm w)).val) (e y)) :
    ∃ (v : Set Y) (r : Set W) (π : W → A), IsOpen v ∧ y ∈ v ∧ IsOpen r ∧
      AnalyticOnNhd ℂ π r ∧ (∀ w ∈ r, Horizontal (fun z ↦ (F (π z)).fil) w) ∧
      ∀ b ∈ v, (ρ b).val ∈ π '' r := by
  let π := fun w ↦ (ρ (e.symm w)).val
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((e.open_target.eventually_mem (e.map_source he)).and ha.eventually_analyticAt)
  let r := Metric.ball (e y) ε
  let v := e.source ∩ e ⁻¹' r
  have hv : IsOpen v := e.isOpen_inter_preimage Metric.isOpen_ball
  have hyv : y ∈ v := ⟨he, Metric.mem_ball_self hε⟩
  have hπ : AnalyticOnNhd ℂ π r := fun _ hw ↦ (hball hw).2
  have hm : MapsTo π r X := fun w _ ↦ (ρ (e.symm w)).property
  refine ⟨v, r, π, hv, hyv, Metric.isOpen_ball, hπ, ?_, ?_⟩
  · obtain ⟨b, hb, hbU⟩ := mem_closure_iff_nhds.mp hy v (hv.mem_nhds hyv)
    have hu : ρ (e.symm (e b)) ∈ U := by rwa [e.left_inv hb.1]
    have ht := hρ.continuousAt.comp (e.symm.continuousAt (e.map_source hb.1))
    refine horizontal_on_preconnected Metric.isOpen_ball (convex_ball _ _).isPreconnected ?_
      (x := e b) hb.2 ?_
    · intro w hw
      obtain ⟨hc, hg⟩ := hF.pullback Metric.isOpen_ball hπ hm hw
      exact ⟨projectedAt_of_chart (hc.eventually (F (π w)).hood_mem_nhds) hg, (F (π w)).pos.anti⟩
    · filter_upwards [Metric.isOpen_ball.mem_nhds hb.2, ht (ho.mem_nhds hu)] with w hw hU
      exact hB.pullback Metric.isOpen_ball hπ hm hw ⟨ρ (e.symm w), hU, rfl⟩
  · intro b hb
    exact ⟨e b, hb.2, congrArg (fun z ↦ (ρ z).val) (e.left_inv hb.1)⟩

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]

/-- The horizontality step of Lemma 4.1 in an embedded complex chart.

The test is only a germ into `X` and may lie entirely outside the dense open `U`.
The proper map only needs dense image. Local charts of its source are needed on
`closure (ρ ⁻¹' U)` alone. Properness supplies a finite cover near the test value,
so neither a countable atlas nor a second resolution is an input. In particular,
`.self_of_nhds` gives the upstream `Horizontal` predicate at the test point. -/
theorem horizontal_of_proper_resolution (hF : HolomorphicOn F X)
    (ho : IsOpen U) (hu : Dense U) (hg : ∀ x ∈ U, SubmersiveGriffithsAt S D F X x.val)
    (hp : IsProperMap ρ) (hd : DenseRange ρ)
    (hchart : ∀ y ∈ closure (ρ ⁻¹' U), ∃ e : OpenPartialHomeomorph Y W,
      y ∈ e.source ∧ AnalyticAt ℂ (fun w ↦ (ρ (e.symm w)).val) (e y))
    {τ : E → A} {a : E} (ha : AnalyticAt ℂ τ a) (hm : ∀ᶠ z in 𝓝 a, τ z ∈ X) :
    ∀ᶠ z in 𝓝 a, Horizontal (fun u ↦ (F (τ u)).fil) z := by
  have hB : SmoothCharts S F X (Subtype.val '' U) := by
    apply smooth_charts (D := D) hF
    rintro _ ⟨x, hx, rfl⟩
    exact hg x hx
  let C := closure (ρ ⁻¹' U)
  have hloc := fun i : C ↦ (hchart i i.property).elim fun e h ↦
    resolution_ball hF hB ho hp.continuous i.property e h.1 h.2
  choose v r π hv hmem hr hπ hhor him using hloc
  have hc : C ⊆ ⋃ i, v i := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩
  obtain ⟨J, hJ⟩ := finite_images_near hp hd hu hv hc ⟨τ a, hm.self_of_nhds⟩
  have hcov : ∀ᶠ z in 𝓝[X] (τ a), z ∈ ⋃ i : J, π i.val '' r i.val := by
    rw [nhdsWithin_eq_map_subtype_coe hm.self_of_nhds, eventually_map]
    filter_upwards [hJ] with z hz
    obtain ⟨i, b, hb, rfl⟩ := hz
    exact mem_iUnion.mpr ⟨i, him _ b hb⟩
  have ht : Tendsto τ (𝓝 a) (𝓝[X] (τ a)) := tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt, hm⟩
  obtain ⟨s, hs, hsopen, has⟩ := mem_nhds_iff.mp
    ((ha.eventually_analyticAt.and hm).and (ht.eventually hcov))
  have hsub : s ⊆ τ ⁻¹' (⋃ i : J, π i.val '' r i.val) := fun _ hz ↦ (hs hz).2
  have htest := horizontal_of_chart_images (π := fun i : J ↦ π i.val)
    (r := fun i : J ↦ r i.val) hF (fun i ↦ hr _) (fun i ↦ hπ _) (fun i ↦ hhor _)
    hsopen (τ := τ) (fun _ hz ↦ (hs hz).1.1) (fun _ hz ↦ (hs hz).1.2)
    (by rw [sdiff_eq_empty.mpr hsub]; exact IsMeagre.empty)
  exact (hsopen.eventually_mem has).mono htest

end Positive.SmoothHorizontality
end
