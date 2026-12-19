import PeriodDifferential
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Extending and descending Griffiths transversality (§4.1)

All statements are local in flat complex coordinates. The filtration on the
smooth test chart can be checked using its ordinary holomorphic flag charts.
The comparison with a resolution only needs equality of germs on the common
refinement. No direction of the map to the resolution needs to be submersive.
-/

noncomputable section
open Filter Topology Module
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge.HodgeGrading Positive.HodgeAdapter

namespace Positive.HorizontalDescent

variable {E W V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {f : E → Fil V} {x : E} {φ : W → E} {a : W}

section Differential

/-- Test the derivative on pullbacks of arbitrary local sections. This includes
both Griffiths transversality (`k = 1`) and the infinitesimal kernel (`k = 0`). -/
theorem dropsAt_map {k : ℤ} {v : W} (ha : AnalyticAt ℂ φ a)
    (h : DropsAt (f ∘ φ) a v k) : DropsAt f (φ a) (fderiv ℂ φ a v) k := by
  intro p s hs hm
  have hd := h p (s ∘ φ) (hs.comp ha) (ha.continuousAt.eventually hm)
  rw [fderiv_comp a hs.differentiableAt ha.differentiableAt] at hd
  exact hd

theorem horizontalAt_of_submersion (ha : AnalyticAt ℂ φ a)
    (hd : Function.Surjective (fderiv ℂ φ a)) (h : HorizontalAt (f ∘ φ) a) :
    HorizontalAt f (φ a) := by
  intro u
  obtain ⟨v, rfl⟩ := hd u
  exact dropsAt_map ha (h v)

/-- Local holomorphic subbundles in a fixed vector space, without any condition
on the derivatives of their sections. -/
def ProjectedAt (f : E → Fil V) (x : E) : Prop :=
  ∀ p, ∃ R : E → V →L[ℂ] V, AnalyticAt ℂ R x ∧
    ∀ᶠ y in 𝓝 x, LinearMap.IsProj (f y p) (R y)

theorem ProjectedAt.comp (hp : ProjectedAt f (φ a)) (ha : AnalyticAt ℂ φ a) :
    ProjectedAt (f ∘ φ) a := by
  intro p
  obtain ⟨R, hR, hr⟩ := hp p
  exact ⟨R ∘ φ, hR.comp ha, ha.continuousAt.eventually hr⟩

/-- Two sections through the same fibre vector have the same derivative modulo
that step, so they give the same transversality test. -/
theorem ProjectedAt.deriv_mem_of_lift {p : ℤ} {s t : E → V} {u : E}
    (hp : ProjectedAt f x) (hf : Antitone (f x)) (hs : IsSection f x p s)
    (ht : IsSection f x p t) (he : t x = s x) (hd : fderiv ℂ t x u ∈ f x (p - 1)) :
    fderiv ℂ s x u ∈ f x (p - 1) := by
  obtain ⟨ha, hm⟩ := hs
  obtain ⟨R, hR, hr⟩ := hp p
  let r := fun y ↦ s y - t y
  have h0 : r x = 0 := sub_eq_zero.mpr he.symm
  have hfix : (fun y ↦ R y (r y)) =ᶠ[𝓝 x] r := by
    filter_upwards [hr, hm, ht.mem] with y hy hsy hty
    exact hy.map_id _ ((f y p).sub_mem hsy hty)
  have hdr : HasFDerivAt r (fderiv ℂ s x - fderiv ℂ t x) x :=
    ha.differentiableAt.hasFDerivAt.sub ht.hol.differentiableAt.hasFDerivAt
  have h₁ := hfix.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_clm_apply hR.differentiableAt hdr.differentiableAt] at h₁
  have h₂ := DFunLike.congr_fun h₁ u
  change R x (fderiv ℂ r x u) + (fderiv ℂ R x u) (r x) = fderiv ℂ r x u at h₂
  rw [h0, map_zero, add_zero] at h₂
  have hmem : fderiv ℂ r x u ∈ f x p := h₂ ▸ hr.self_of_nhds.map_mem (fderiv ℂ r x u)
  have hsum := (f x (p - 1)).add_mem (hf (show p - 1 ≤ p by omega) hmem) hd
  rw [show fderiv ℂ r x = fderiv ℂ s x - fderiv ℂ t x from hdr.fderiv,
    sub_apply, sub_add_cancel] at hsum
  exact hsum

/-- Pass from the existential lift test to all sections of a decreasing
filtration without a polarization. -/
theorem ProjectedAt.all_sections (hp : ProjectedAt f x) (hf : Antitone (f x))
    (h : Horizontal f x) : HorizontalAt f x := by
  intro u p s ha hm
  obtain ⟨t, ht, he, hd⟩ := h.lift p _ hm.self_of_nhds
  exact hp.deriv_mem_of_lift hf ⟨ha, hm⟩ ht he (hd u)

variable [FiniteDimensional ℂ V]

/-- Closedness of the directional test, even with varying tangent vector.
Only continuity of the lower-step projectors at the limit is needed here. -/
theorem dropsAt_of_frequently {k : ℤ} {u : E → E} (hu : ContinuousAt u x)
    (hp : ∀ p, ∃ R : E → V →L[ℂ] V, ContinuousAt R x ∧
      ∀ᶠ y in 𝓝 x, LinearMap.IsProj (f y p) (R y))
    (hd : ∃ᶠ y in 𝓝 x, DropsAt f y (u y) k) : DropsAt f x (u x) k := by
  intro p s hs hm
  obtain ⟨R, hc, hr⟩ := hp (p - k)
  let D := fun y ↦ fderiv ℂ s y (u y)
  have hd' : ContDiffAt ℂ 1 s x := hs.contDiffAt
  have hD : ContinuousAt D x := (hd'.continuousAt_fderiv one_ne_zero).clm_apply hu
  have he : ∃ᶠ y in 𝓝 x, R y (D y) - D y ∈ ({0} : Set V) := by
    refine (hd.and_eventually (hr.and (hs.eventually_analyticAt.and hm.eventually_nhds))).mono ?_
    rintro y ⟨hy, hR, hsy, hmy⟩
    exact sub_eq_zero.mpr (hR.map_id _ (hy p s hsy hmy))
  have hz : R x (D x) - D x = 0 :=
    isClosed_singleton.mem_of_frequently_of_tendsto he ((hc.clm_apply hD).sub hD)
  change D x ∈ f x (p - k)
  rw [← sub_eq_zero.mp hz]
  exact hr.self_of_nhds.map_mem _

theorem ProjectedAt.horizontal (hp : ProjectedAt f x) (h : HorizontalAt f x) :
    Horizontal f x where
  rank p := by
    obtain ⟨R, ha, hr⟩ := hp p
    exact (rank_germ ha.continuousAt hr).mono fun _ he ↦ he.le
  lift p v hv := by
    obtain ⟨s, hs, hm, he⟩ := hasSectionsAt_of_projections hp p v hv
    exact ⟨s, ⟨hs, hm⟩, he, fun u ↦ h u p s hs hm⟩

/-- A single germ of analytic projections suffices at the limit. -/
theorem ProjectedAt.horizontal_of_frequently (hp : ProjectedAt f x)
    (hd : ∃ᶠ y in 𝓝 x, HorizontalAt f y) : Horizontal f x := by
  apply hp.horizontal
  intro u
  refine dropsAt_of_frequently (u := fun _ ↦ u) continuousAt_const ?_ (hd.mono fun _ h ↦ h u)
  intro p
  obtain ⟨R, ha, hr⟩ := hp p
  exact ⟨R, ha.continuousAt, hr⟩

/-- Density is relative to the test domain. No connectedness or openness of
that domain or of the good set is required. -/
theorem horizontal_of_dense {s d : Set E} (hd : s ⊆ closure d) (hds : d ⊆ s)
    (hf : ∀ y ∈ s, ProjectedAt f y ∧ Antitone (f y))
    (hh : ∀ y ∈ d, Horizontal f y) : ∀ y ∈ s, Horizontal f y := by
  intro y hy
  apply (hf y hy).1.horizontal_of_frequently
  refine (mem_closure_iff_frequently.mp (hd hy)).mono fun z hz ↦ ?_
  have hp := hf z (hds hz)
  exact hp.1.all_sections hp.2 (hh z hz)

end Differential

section Flags

variable [FiniteDimensional ℂ V] {M : Model V} {F : E → Flag M} {B : Flag M}

/-- Ordinary holomorphy in one flag chart produces projections at every index,
including the constant steps outside the finite chart. -/
theorem projectedAt_of_chart (hh : ∀ᶠ y in 𝓝 x, F y ∈ B.hood)
    (ha : AnalyticAt ℂ (fun y ↦ B.chart (F y)) x) :
    ProjectedAt (fun y ↦ (F y).fil) x := by
  intro p
  refine ⟨fun y ↦ B.graph (F y) p, ?_, ?_⟩
  · by_cases hi : p ∈ M.steps
    · exact analyticAt_pi_iff.mp ha ⟨p, hi⟩
    have he : (fun y ↦ B.graph (F y) p) = fun _ ↦ B.graph B p := by
      ext1 y
      simp [Flag.graph, Flag.P_eq_P (Flag.outside (F y) B hi)]
    rw [he]
    exact analyticAt_const
  · filter_upwards [hh] with y hy
    exact ⟨B.graph_mem (F y) p, fun _ hv ↦ Flag.graph_eq hy hv⟩

/-- Extension across an arbitrary boundary of the horizontal locus in a
holomorphic positive flag chart. No condition on the size of the boundary. -/
theorem horizontal_of_closure {d : Set E} (hx : x ∈ closure d)
    (hc : ContinuousAt F x) (ha : AnalyticAt ℂ (fun y ↦ (F x).chart (F y)) x)
    (hd : ∀ y ∈ d, Horizontal (fun z ↦ (F z).fil) y) :
    Horizontal (fun y ↦ (F y).fil) x := by
  have hp := projectedAt_of_chart (hc.eventually (F x).hood_mem_nhds) ha
  exact hp.horizontal_of_frequently ((mem_closure_iff_frequently.mp hx).mono fun y hy ↦
    all_sections (hd y hy))

end Flags

section Submersion

variable [FiniteDimensional ℂ E]

/-- Slice the source along a right inverse of the differential, then invert
on this slice. The source need not have the same dimension as the target. -/
theorem analytic_section_of_submersion (ha : AnalyticAt ℂ φ a)
    (hd : Function.Surjective (fderiv ℂ φ a)) :
    ∃ σ : E → W, AnalyticAt ℂ σ (φ a) ∧ σ (φ a) = a ∧
      (φ ∘ σ) =ᶠ[𝓝 (φ a)] id := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hd
  let i := fun z ↦ a + L z
  have hi : i 0 = a := by simp [i]
  have hai : AnalyticAt ℂ i 0 := analyticAt_const.add (L.analyticAt _)
  have hg : AnalyticAt ℂ (φ ∘ i) 0 := ha.comp_of_eq hai hi
  let I := ContinuousLinearEquiv.refl ℂ E
  have hdg : fderiv ℂ (φ ∘ i) 0 = I.toContinuousLinearMap := by
    rw [fderiv_comp 0 (hi.symm ▸ ha.differentiableAt) hai.differentiableAt, hi,
      (show HasFDerivAt i L 0 from L.hasFDerivAt.const_add a).fderiv]
    ext v
    exact hL v
  have hstrict : HasStrictFDerivAt (φ ∘ i) I.toContinuousLinearMap 0 := hdg ▸ hg.hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph (φ ∘ i)
  have h0 : (0 : E) ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hval : e 0 = φ a := congrArg φ hi
  have he : AnalyticAt ℂ e.symm (e 0) := e.analyticAt_symm' (i := I) h0 hg hdg
  refine ⟨i ∘ e.symm, ?_, ?_, ?_⟩
  · rw [← hval]
    exact hai.comp_of_eq he (e.left_inv h0)
  · rw [← hval, Function.comp_apply, e.left_inv h0, hi]
  · rw [← hval]
    filter_upwards [e.open_target.mem_nhds (e.map_source h0)] with y hy
    exact e.right_inv hy

/-- Descent of the *whole* upstream predicate at a submersion, including its
rank bound and holomorphic lifts, without any regularity hypothesis on `f`. -/
theorem horizontal_of_submersion (ha : AnalyticAt ℂ φ a)
    (hd : Function.Surjective (fderiv ℂ φ a)) (h : Horizontal (f ∘ φ) a) :
    Horizontal f (φ a) := by
  obtain ⟨σ, hs, he, hr⟩ := analytic_section_of_submersion ha hd
  have h' : Horizontal (f ∘ φ) (σ (φ a)) := by rwa [he]
  exact (h'.comp hs).congr (hr.fun_comp f)

end Submersion

section Descent

variable {s : Set E} {t d : Set W}

omit [NormedSpace ℂ E] [NormedSpace ℂ W] in
/-- Dominance and density upstairs imply density of the image of the good
points. Continuity only along the good set at each source point suffices. -/
theorem dense_image_of_dense (hdom : s ⊆ closure (φ '' t)) (hd : t ⊆ closure d)
    (hc : ∀ w ∈ t, ContinuousWithinAt φ d w) : s ⊆ closure (φ '' d) := by
  refine hdom.trans (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨w, hw, rfl⟩
  exact (hc w hw).mem_closure_image (hd hw)

variable [FiniteDimensional ℂ V]

/-- Descent on a test chart of arbitrary dimension. Only differentials at the
specified dense set upstairs are tested. The map need not be onto the chart. -/
theorem horizontal_of_dense_submersions (hf : ∀ y ∈ s, ProjectedAt f y ∧ Antitone (f y))
    (hdom : s ⊆ closure (φ '' t)) (hd : t ⊆ closure d)
    (hc : ∀ w ∈ t, ContinuousWithinAt φ d w) (hm : Set.MapsTo φ d s)
    (ha : ∀ w ∈ d, AnalyticAt ℂ φ w) (hs : ∀ w ∈ d, Function.Surjective (fderiv ℂ φ w))
    (hh : ∀ w ∈ d, Horizontal (f ∘ φ) w) : ∀ y ∈ s, Horizontal f y := by
  refine horizontal_of_dense (dense_image_of_dense hdom hd hc) hm.image_subset hf ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hp, ht⟩ := hf _ (hm hw)
  exact hp.horizontal (horizontalAt_of_submersion (ha w hw) (hs w hw)
    ((hp.comp (ha w hw)).all_sections ht (hh w hw)))

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
  {M : Model V} {F : E → Flag M} {G : R → Flag M} {ψ : W → R} {r b : Set R}

/-- Both extensions in §4.1. The first is on a resolution `r`, from `b`.
The second is on the smooth test chart `s`, via a common refinement `t`.
The germ identity only concerns the two local lifts near points of `d`.
In particular the map `ψ` may land entirely outside the original good set `b`. -/
theorem horizontal_of_refinement
    (hF : ∀ y ∈ s, ContinuousAt F y ∧ AnalyticAt ℂ (fun z ↦ (F y).chart (F z)) y)
    (hG : ∀ y ∈ r, ContinuousAt G y ∧ AnalyticAt ℂ (fun z ↦ (G y).chart (G z)) y)
    (hb : r ⊆ closure b) (hh : ∀ z ∈ b, Horizontal (fun y ↦ (G y).fil) z)
    (hdom : s ⊆ closure (φ '' t)) (hd : t ⊆ closure d)
    (hc : ∀ w ∈ t, ContinuousWithinAt φ d w) (hm : Set.MapsTo φ d s) (hr : Set.MapsTo ψ d r)
    (ha : ∀ w ∈ d, AnalyticAt ℂ φ w) (hs : ∀ w ∈ d, Function.Surjective (fderiv ℂ φ w))
    (hp : ∀ w ∈ d, AnalyticAt ℂ ψ w)
    (he : ∀ w ∈ d, (fun u ↦ (G (ψ u)).fil) =ᶠ[𝓝 w] (fun u ↦ (F (φ u)).fil)) :
    ∀ y ∈ s, Horizontal (fun z ↦ (F z).fil) y := by
  refine horizontal_of_dense_submersions ?_ hdom hd hc hm ha hs ?_
  · intro y hy
    obtain ⟨hcy, hay⟩ := hF y hy
    exact ⟨projectedAt_of_chart (hcy.eventually (F y).hood_mem_nhds) hay, (F y).pos.anti⟩
  · intro w hw
    obtain ⟨hcz, haz⟩ := hG _ (hr hw)
    have h := horizontal_of_closure (hb (hr hw)) hcz haz hh
    exact (h.comp (hp w hw)).congr (he w hw)

end Descent

section Generic

variable [FiniteDimensional ℂ E] {t d : Set W} {s : Set E}

/-- A single submersive point suffices on a connected open chart. Restrict the
Jacobian to a fixed slice splitting the differential at `a`. The resulting
holomorphic determinant is `1` at `a`, hence nonzero on a dense open. -/
theorem submersions_of_one (ho : IsOpen t) (ht : IsPreconnected t)
    (hφ : AnalyticOnNhd ℂ φ t) (ha : a ∈ t) (hs : Function.Surjective (fderiv ℂ φ a)) :
    ∃ d ⊆ t, IsOpen d ∧ t ⊆ closure d ∧ ∀ w ∈ d, Function.Surjective (fderiv ℂ φ w) := by
  obtain ⟨L, hL⟩ := (fderiv ℂ φ a).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let A := fun w ↦ (fderiv ℂ φ w).toLinearMap.comp L
  let J := fun w ↦ LinearMap.det (A w)
  have hj : AnalyticOnNhd ℂ J t := by
    intro w hw
    let b := Module.finBasis ℂ E
    have hcoord (i j) : AnalyticAt ℂ (fun u ↦ LinearMap.toMatrix b b (A u) i j) w := by
      simp_rw [LinearMap.toMatrix_apply]
      exact ((b.coord i).toContinuousLinearMap.analyticAt _).comp
        (((ContinuousLinearMap.apply ℂ E (L (b j))).analyticAt _).comp (hφ w hw).fderiv)
    unfold J
    simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun i _ ↦ hcoord (σ i) i)
  have h1 : J a = 1 := by simp [J, A, hL]
  refine ⟨{w | w ∈ t ∧ J w ≠ 0}, fun _ hw ↦ hw.1, ?_, ?_, ?_⟩
  · rw [isOpen_iff_eventually]
    rintro w ⟨hw, hn⟩
    exact (ho.eventually_mem hw).and ((hj w hw).continuousAt.eventually_ne hn)
  · intro w hw
    apply mem_closure_iff_frequently.mpr
    intro hn
    have hz : ∀ᶠ z in 𝓝 w, J z = 0 := by
      filter_upwards [hn, ho.eventually_mem hw] with z hnz hz
      exact not_not.mp fun h ↦ hnz ⟨hz, h⟩
    exact one_ne_zero (h1.symm.trans
      (hj.eqOn_zero_of_preconnected_of_eventuallyEq_zero ht hw hz ha))
  · rintro w ⟨_, h⟩
    have hu := (LinearMap.isUnit_iff_isUnit_det (A w)).mpr (isUnit_iff_ne_zero.mpr h)
    have hu' : Function.Surjective (A w) := ((Module.End.isUnit_iff _).mp hu).2
    intro v
    obtain ⟨z, hz⟩ := hu' v
    exact ⟨L z, hz⟩

/-- For an equidimensional generically locally discrete test map, no tangent
hypothesis is necessary. Apply the rank result for period differentials to `φ`. -/
theorem submersions_of_discrete [FiniteDimensional ℂ W] (he : finrank ℂ W = finrank ℂ E)
    (ho : IsOpen t) (hφ : AnalyticOnNhd ℂ φ t) (hd : d ⊆ t) (hod : IsOpen d)
    (hden : t ⊆ closure d) (hi : ∀ w ∈ d, ∀ᶠ z in 𝓝 w, φ z = φ w → z = w) :
    ∃ u ⊆ t, IsOpen u ∧ t ⊆ closure u ∧ ∀ w ∈ u, Function.Surjective (fderiv ℂ φ w) := by
  obtain ⟨hu, htu⟩ := PeriodDifferential.analytic_full_rank_open_dense ho hod hd hden hφ hi
  refine ⟨_, fun _ hw ↦ hw.1, hu, htu, fun w hw ↦ ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℂ φ w).toLinearMap) he).mp (PeriodDifferential.full_rank_iff.mp hw.2)

/-- The image of the good locus itself is open. This uses local holomorphic
sections instead of a global choice of lifts or properness. -/
theorem isOpen_submersion_image (ho : IsOpen d) (ha : AnalyticOnNhd ℂ φ d)
    (hs : ∀ w ∈ d, Function.Surjective (fderiv ℂ φ w)) : IsOpen (φ '' d) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨σ, hσ, he, hr⟩ := analytic_section_of_submersion (ha w hw) (hs w hw)
  have h : ∀ᶠ y in 𝓝 (φ w), σ y ∈ d := hσ.continuousAt.eventually
    (ho.eventually_mem (he.symm ▸ hw))
  filter_upwards [h, hr] with y hy ey
  exact ⟨σ y, hy, ey⟩

/-- The dense open in the test chart can be constructed even for arbitrary
raw filtrations. Regularity downstairs is only needed for the last extension. -/
theorem dense_open_horizontal (hdom : s ⊆ closure (φ '' t)) (hmap : Set.MapsTo φ t s)
    (ha : AnalyticOnNhd ℂ φ t) (hh : ∀ w ∈ t, Horizontal (f ∘ φ) w)
    (hg : ∃ d ⊆ t, IsOpen d ∧ t ⊆ closure d ∧ ∀ w ∈ d, Function.Surjective (fderiv ℂ φ w)) :
    ∃ u ⊆ s, IsOpen u ∧ s ⊆ closure u ∧ ∀ y ∈ u, Horizontal f y := by
  obtain ⟨d, hdt, ho, hd, hs⟩ := hg
  refine ⟨φ '' d, fun _ h ↦ ?_, isOpen_submersion_image ho (ha.mono hdt) hs,
    dense_image_of_dense hdom hd (fun w hw ↦ (ha w hw).continuousAt.continuousWithinAt), ?_⟩
  · obtain ⟨w, hw, rfl⟩ := h
    exact hmap (hdt hw)
  · rintro _ ⟨w, hw, rfl⟩
    exact horizontal_of_submersion (ha w (hdt hw)) (hs w hw) (hh w (hdt hw))

end Generic

section Continuation

variable [FiniteDimensional ℂ V] {s : Set E}

/-- Analytic continuation through varying flag charts. Work one filtration
index and one tangent vector at a time, so no uniform neighbourhood over all
integer steps is required. In a ball use the sections `R z v` and test their
derivatives against a projector `Q` onto the preceding step. -/
theorem horizontal_on_preconnected (ho : IsOpen s) (hc : IsPreconnected s)
    (hf : ∀ y ∈ s, ProjectedAt f y ∧ Antitone (f y))
    (hx : x ∈ s) (hh : ∀ᶠ y in 𝓝 x, Horizontal f y) :
    ∀ y ∈ s, Horizontal f y := by
  intro y hy
  apply (hf y hy).1.horizontal
  intro u p σ hσ hm
  let P := fun z ↦ ∀ τ, IsSection f z p τ → fderiv ℂ τ z u ∈ f z (p - 1)
  let U := {z | ∀ᶠ w in 𝓝 z, P w}
  have hxU : x ∈ U := by
    filter_upwards [ho.eventually_mem hx, hh] with z hz hhz τ hτ
    exact (hf z hz).1.all_sections (hf z hz).2 hhz u p τ hτ.hol hτ.mem
  suffices h : closure U ∩ s ⊆ U by
    have hu := hc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨x, hx, hxU⟩ h
    have hP : ∀ᶠ w in 𝓝 y, P w := hu hy
    exact hP.self_of_nhds σ ⟨hσ, hm⟩
  rintro b ⟨hb, hbs⟩
  obtain ⟨R, hR, hr⟩ := (hf b hbs).1 p
  obtain ⟨Q, hQ, hq⟩ := (hf b hbs).1 (p - 1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((ho.eventually_mem hbs).and
    ((hR.eventually_analyticAt.and hr).and (hQ.eventually_analyticAt.and hq)))
  obtain ⟨c, hcu, hcb⟩ := Metric.mem_closure_iff.mp hb ε hε
  have hcB : c ∈ Metric.ball b ε := Metric.mem_ball.mpr (by rwa [dist_comm])
  have hcP : ∀ᶠ z in 𝓝 c, P z := hcu
  have sec (v : V) (z : E) (hz : z ∈ Metric.ball b ε) :
      IsSection f z p (fun w ↦ R w v) := by
    refine ⟨((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp (hball hz).2.1.1, ?_⟩
    filter_upwards [Metric.isOpen_ball.eventually_mem hz] with w hw
    exact (hball hw).2.1.2.map_mem v
  change ∀ᶠ z in 𝓝 b, P z
  filter_upwards [Metric.ball_mem_nhds b hε] with z hz τ hτ
  obtain ⟨hp, hanti⟩ := hf z (hball hz).1
  let v := τ z
  refine hp.deriv_mem_of_lift hanti hτ (sec v z hz)
    ((hball hz).2.1.2.map_id v hτ.mem.self_of_nhds) ?_
  let D := fun w ↦ fderiv ℂ (fun l ↦ R l v) w u
  have ha : AnalyticOnNhd ℂ (fun w ↦ Q w (D w) - D w) (Metric.ball b ε) := by
    intro w hw
    have hd : AnalyticAt ℂ D w := ((ContinuousLinearMap.apply ℂ V u).analyticAt _).comp
      (sec v w hw).hol.fderiv
    exact (((ContinuousLinearMap.id ℂ (V →L[ℂ] V)).analyticAt_bilinear _).comp
      ((hball hw).2.2.1.prod hd)).sub hd
  have hzero : (fun w ↦ Q w (D w) - D w) =ᶠ[𝓝 c] 0 := by
    filter_upwards [Metric.isOpen_ball.eventually_mem hcB, hcP] with w hw hwP
    exact sub_eq_zero.mpr ((hball hw).2.2.2.map_id _ (hwP _ (sec v w hw)))
  have hz' : Q z (D z) - D z = 0 :=
    ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball b ε).isPreconnected hcB hzero hz
  change D z ∈ f z (p - 1)
  rw [← sub_eq_zero.mp hz']
  exact (hball hz).2.2.2.map_mem _

variable [FiniteDimensional ℂ E] [CompleteSpace W]

/-- A single submersion germ detects horizontality on the connected test
chart when the pullback is horizontal throughout a neighbourhood upstairs. -/
theorem horizontal_on_preconnected_of_submersion (ho : IsOpen s) (hc : IsPreconnected s)
    (hf : ∀ y ∈ s, ProjectedAt f y ∧ Antitone (f y)) (ha : φ a ∈ s)
    (hφ : AnalyticAt ℂ φ a) (hd : Function.Surjective (fderiv ℂ φ a))
    (hh : ∀ᶠ w in 𝓝 a, Horizontal (f ∘ φ) w) : ∀ y ∈ s, Horizontal f y := by
  obtain ⟨σ, hσ, he, hr⟩ := analytic_section_of_submersion hφ hd
  apply horizontal_on_preconnected ho hc hf ha
  have h : ∀ᶠ w in 𝓝 (σ (φ a)), Horizontal (f ∘ φ) w := by rwa [he]
  filter_upwards [hσ.continuousAt.eventually h, hσ.eventually_analyticAt,
    hr.eventually_nhds] with y hy hsy hry
  exact (hy.comp hsy).congr (Filter.EventuallyEq.fun_comp hry f)

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
  {M : Model V} {F : E → Flag M} {G : R → Flag M} {ψ : W → R} {r b : Set R}

/-- Connected-chart version of §4.1. It only takes one local comparison on
one refinement chart, with a surjective differential towards the test chart.
Neither a globally defined refinement over the test domain nor an assumption
on the image of its good locus is needed. -/
theorem horizontal_of_one_refinement [CompleteSpace R] (ho : IsOpen s) (hc : IsPreconnected s)
    (hF : ∀ y ∈ s, ContinuousAt F y ∧ AnalyticAt ℂ (fun z ↦ (F y).chart (F z)) y)
    (hG : ∀ y ∈ r, ContinuousAt G y ∧ AnalyticAt ℂ (fun z ↦ (G y).chart (G z)) y)
    (hb : r ⊆ closure b) (hh : ∀ z ∈ b, Horizontal (fun y ↦ (G y).fil) z)
    (ha : φ a ∈ s) (hr : r ∈ 𝓝 (ψ a)) (hφ : AnalyticAt ℂ φ a)
    (hd : Function.Surjective (fderiv ℂ φ a)) (hψ : AnalyticAt ℂ ψ a)
    (he : (fun u ↦ (G (ψ u)).fil) =ᶠ[𝓝 a] (fun u ↦ (F (φ u)).fil)) :
    ∀ y ∈ s, Horizontal (fun z ↦ (F z).fil) y := by
  refine horizontal_on_preconnected_of_submersion ho hc ?_ ha hφ hd ?_
  · intro y hy
    obtain ⟨hcy, hay⟩ := hF y hy
    exact ⟨projectedAt_of_chart (hcy.eventually (F y).hood_mem_nhds) hay, (F y).pos.anti⟩
  · have hm : ∀ᶠ w in 𝓝 a, ψ w ∈ r := hψ.continuousAt hr
    filter_upwards [hm, hψ.eventually_analyticAt, he.eventually_nhds] with w hw hp hwe
    obtain ⟨hcz, haz⟩ := hG _ hw
    exact ((horizontal_of_closure (hb hw) hcz haz hh).comp hp).congr hwe

end Continuation

section Lifts

variable {M : Model V} {obs : E → Set (Fil V)}

/-- Pull back the local observation equation together with the horizontal lift. -/
theorem lifts_comp [CompleteSpace E] (ha : AnalyticAt ℂ φ a) (h : M.Lifts obs f (φ a)) :
    M.Lifts (obs ∘ φ) (f ∘ φ) a := by
  filter_upwards [ha.continuousAt.eventually h, ha.eventually_analyticAt] with w hw haw
  exact ⟨hw.1, hw.2.1.comp haw, hw.2.2⟩

variable [FiniteDimensional ℂ E] [CompleteSpace W]

/-- Detect the full local lift predicate after a submersive base change. -/
theorem lifts_comp_iff (ha : AnalyticAt ℂ φ a) (hd : Function.Surjective (fderiv ℂ φ a)) :
    M.Lifts (obs ∘ φ) (f ∘ φ) a ↔ M.Lifts obs f (φ a) := by
  refine ⟨fun h ↦ ?_, lifts_comp ha⟩
  obtain ⟨σ, hσ, he, hr⟩ := analytic_section_of_submersion ha hd
  have h' : M.Lifts (obs ∘ φ) (f ∘ φ) (σ (φ a)) := by rwa [he]
  filter_upwards [lifts_comp hσ h', hr.eventually_nhds] with y hy hry
  have eq : ((f ∘ φ) ∘ σ) =ᶠ[𝓝 y] f := Filter.EventuallyEq.fun_comp hry f
  have eo : ((obs ∘ φ) ∘ σ) y = obs y := congrArg obs (Filter.EventuallyEq.eq_of_nhds hry)
  exact ⟨eq.eq_of_nhds ▸ hy.1, hy.2.1.congr eq, eo.symm.trans (hy.2.2.trans
    (congrArg M.orbit eq.eq_of_nhds))⟩

/-- Existence descends even if the given lift upstairs need not be constant on
fibres. Restriction along the section gives a new lift of the observations. -/
theorem exists_lifts_comp_iff (ha : AnalyticAt ℂ φ a)
    (hd : Function.Surjective (fderiv ℂ φ a)) :
    (∃ g, M.Lifts (obs ∘ φ) g a) ↔ ∃ f, M.Lifts obs f (φ a) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨σ, hσ, he, hr⟩ := analytic_section_of_submersion ha hd
    have h : M.Lifts (obs ∘ φ) g (σ (φ a)) := by rwa [he]
    refine ⟨g ∘ σ, ?_⟩
    filter_upwards [lifts_comp hσ h, hr] with y hy hφ
    exact ⟨hy.1, hy.2.1, (congrArg obs hφ).symm.trans hy.2.2⟩
  · rintro ⟨g, hg⟩
    exact ⟨g ∘ φ, lifts_comp ha hg⟩

omit [FiniteDimensional ℂ E] [CompleteSpace W] in
/-- The differential kernel transforms by inverse image for a local positive
lift. No global positivity away from the germ is required. -/
theorem invisible_pullback [FiniteDimensional ℂ V] (h : M.Lifts obs f (φ a))
    (ha : AnalyticAt ℂ φ a) :
    invisible (f ∘ φ) a = (invisible f (φ a)).comap (fderiv ℂ φ a).toLinearMap := by
  obtain ⟨F, he, _⟩ := fixed_flags (M := M) (h.mono fun _ hy ↦ hy.1)
    (U := Set.univ) univ_mem (Set.empty_subset _)
  have hh := h.self_of_nhds.2.1.congr he
  have he' : (f ∘ φ) =ᶠ[𝓝 a] (fun w ↦ (F (φ w)).fil) := ha.continuousAt.eventually he
  rw [invisible_congr he, invisible_congr he']
  ext v
  exact hh.invisible_comp ha v

/-- A period lift detected upstairs has injective period differential below
exactly when the only invisible directions upstairs are vertical. -/
theorem invisible_eq_bot_iff_vertical [FiniteDimensional ℂ V] (ha : AnalyticAt ℂ φ a)
    (hd : Function.Surjective (fderiv ℂ φ a)) (h : M.Lifts (obs ∘ φ) (f ∘ φ) a) :
    invisible f (φ a) = ⊥ ↔ invisible (f ∘ φ) a = LinearMap.ker (fderiv ℂ φ a).toLinearMap := by
  rw [invisible_pullback ((lifts_comp_iff ha hd).mp h) ha]
  exact (Submodule.comap_injective_of_surjective (f := (fderiv ℂ φ a).toLinearMap) hd).eq_iff.symm

end Lifts

end Positive.HorizontalDescent
end
