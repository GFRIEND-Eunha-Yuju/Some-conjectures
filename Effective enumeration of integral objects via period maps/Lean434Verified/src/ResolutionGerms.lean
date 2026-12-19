import ResolutionAnalytic
import ResolutionPeriod

/-!
# Continuing local positive flags over a resolution fibre (§6)

We work with `Model.orbit` and the actual horizontal filtrations. The discrete spanning
marking makes the changes of marking countable. On a connected open the projections of
a horizontal flag satisfy the identity principle. Thus the translated branches give a
covering of germs, even if some marking changes fix a flag or an entire branch.

A section on a single compact fibre thickens to an open neighbourhood. Properness
then gives a saturated neighbourhood for the analytic descent of `ResolutionAnalytic`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.ResolutionAnalytic

namespace Positive.ResolutionGerms

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V}

section Markings

/-- The changes of marking in the definition of `Model.orbit`. -/
def Marking (M : Model V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | (∀ u v, M.h (g u) (g v) = M.h u v) ∧ (∀ v, g v ∈ M.Λ ↔ v ∈ M.Λ)}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ Iff.rfl⟩
  mul_mem' ha hb := ⟨fun u v ↦ (ha.1 _ _).trans (hb.1 u v), fun v ↦ (ha.2 _).trans (hb.2 v)⟩
  inv_mem' := by
    intro g hg
    exact ⟨fun u v ↦ by rw [← hg.1]; simp, fun v ↦ by rw [← hg.2]; simp⟩

/-- The image of a finite spanning subset determines the change of marking. -/
theorem countable_marking (M : Model V) : Countable (Marking M) := by
  classical
  have hd : DiscreteTopology M.Λ := isDiscrete_iff_discreteTopology.mp M.discrete
  let : Countable M.Λ := separableSpace_iff_countable.mp inferInstance
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := ℂ) M.Λ).mp (by rw [M.spans]; exact Module.Finite.fg_top)
  let ev (g : Marking M) (a : s) : M.Λ := ⟨g.val a, (g.property.2 _).mpr (hs a.property)⟩
  apply Function.Injective.countable (f := ev)
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have he : EqOn g.val.toLinearMap h.val.toLinearMap (s : Set V) :=
    fun w hw ↦ congrArg Subtype.val (congrFun e ⟨w, hw⟩)
  exact LinearMap.eqOn_span he (show v ∈ Submodule.span ℂ (s : Set V) by rw [← hspan, M.spans]; trivial)

/-- The positive flag after changing marking. -/
def move (g : Marking M) (B : Flag M) : Flag M where
  fil i := (B.fil i).map g.val.toLinearMap
  pos := by
    constructor
    · exact fun _ _ h ↦ Submodule.map_mono (B.pos.anti h)
    · simp [B.pos.top]
    · simp [B.pos.bot]
    · rintro i _ ⟨v, hv, rfl⟩ hn h
      change 0 < _ * (M.h (g.val v) (g.val v)).re
      rw [g.property.1]
      refine B.pos.pos i v hv (by rintro rfl; exact hn (map_zero _)) fun w hw ↦ ?_
      rw [← g.property.1]
      exact h _ ⟨w, hw, rfl⟩

omit [FiniteDimensional ℂ V] in
private theorem mem_move (g : Marking M) (B : Flag M) (i : ℤ) (v : V) :
    g.val v ∈ (move g B).fil i ↔ v ∈ B.fil i := by
  change _ ∈ (B.fil i).map g.val.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℂ V] in
private theorem orbit_self (B : Flag M) : B.fil ∈ M.orbit B.fil :=
  ⟨LinearEquiv.refl ℂ V, fun _ _ ↦ rfl, fun _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

omit [FiniteDimensional ℂ V] in
private theorem move_of_orbit {B C : Flag M} (h : C.fil ∈ M.orbit B.fil) :
    ∃ g : Marking M, C = move g B := by
  obtain ⟨e, hh, hl, he⟩ := h
  let g : Marking M := ⟨e, hh, hl⟩
  refine ⟨g, VHS.Flag.ext ?_⟩
  ext i v
  obtain ⟨w, rfl⟩ := g.val.surjective v
  exact (he i w).trans (mem_move g B i w).symm

omit [FiniteDimensional ℂ V] in
private theorem move_orbit (g : Marking M) (B : Flag M) :
    M.orbit (move g B).fil = M.orbit B.fil := by
  ext A
  constructor
  · rintro ⟨e, hh, hl, he⟩
    exact ⟨g.val.trans e, fun u v ↦ (hh _ _).trans (g.property.1 u v),
      fun v ↦ (hl _).trans (g.property.2 v), fun i v ↦ (he i _).trans (mem_move g B i v)⟩
  · rintro ⟨e, hh, hl, he⟩
    refine ⟨g.val.symm.trans e, fun u v ↦ (hh _ _).trans ((g⁻¹).property.1 u v),
      fun v ↦ (hl _).trans ((g⁻¹).property.2 v), ?_⟩
    intro i v
    obtain ⟨w, rfl⟩ := g.val.surjective v
    rw [mem_move, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, he]

/-- A fixed change of marking preserves the full section-lifting condition. -/
theorem move_horizontal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Flag M} {x : E} (g : Marking M) (h : Horizontal (fun z ↦ (F z).fil) x) :
    Horizontal (fun z ↦ (move g (F z)).fil) x := by
  constructor
  · intro i
    have rank (z : E) : Module.finrank ℂ ((move g (F z)).fil i) = Module.finrank ℂ ((F z).fil i) :=
      (g.val.submoduleMap ((F z).fil i)).finrank_eq.symm
    exact (h.rank i).mono fun z hz ↦ by rw [rank, rank]; exact hz
  · intro i v hv
    obtain ⟨w, rfl⟩ := g.val.surjective v
    obtain ⟨t, ht, hw, hd⟩ := h.lift i w ((mem_move ..).mp hv)
    refine ⟨g.val ∘ t, ⟨(g.val.toContinuousLinearEquiv.analyticAt _).comp ht.hol,
      ht.mem.mono fun z hz ↦ (mem_move ..).mpr hz⟩, congrArg g.val hw, fun a ↦ ?_⟩
    have he : fderiv ℂ (g.val ∘ t) x a = g.val (fderiv ℂ t x a) := DFunLike.congr_fun
      (g.val.toContinuousLinearEquiv.hasFDerivAt.comp x ht.hol.differentiableAt.hasFDerivAt).fderiv a
    rw [he]
    exact (mem_move ..).mpr (hd a)

end Markings

variable {K : Type} [Field K] {X R : Scheme.{0}} {π : X ⟶ Sp K} {ρ : R ⟶ Sp K}
  {s : (Sp K).pt ℂ} {p : R ⟶ X}

section Analytic

variable {F G : ρ.An s → Flag M} {U : Set (ρ.An s)} {y : ρ.An s}

omit [FiniteDimensional ℂ V] in
private theorem pull_chart (hf : HorizontalInCharts F U) {n : ℕ}
    (c : Chart (ρ.An s) (Cn n)) {z : Cn n} (hz : z ∈ c.target) (hu : c.symm z ∈ U) :
    Horizontal (fun w ↦ (F (c.symm w)).fil) z := by
  obtain ⟨_, d, hd, h⟩ := hf _ hu
  have ha : AnalyticAt ℂ (d ∘ c.symm) z := ((d.regAt hd).comp (c.symm_regAt hz)).analyticAt
  apply (h.comp (φ := d ∘ c.symm) (z := z) ha).congr
  filter_upwards [(c.symm_regAt hz).continuousAt.eventually (d.eventually_left_inv hd)] with w hw
  exact congrArg (fun b ↦ (F b).fil) hw

omit [FiniteDimensional ℂ V] in
private theorem ball_inside {n : ℕ} (c : Chart (ρ.An s) (Cn n)) (hy : y ∈ c.source)
    (hu : U ∈ 𝓝 y) : ∃ r > 0, Metric.ball (c y) r ⊆ c.target ∩ c.symm ⁻¹' U := by
  have h : U ∈ 𝓝 (c.symm (c y)) := by rwa [c.left_inv hy]
  exact Metric.mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds (c.map_source hy))
    ((c.symm_regAt (c.map_source hy)).continuousAt.preimage_mem_nhds h))

/-- Real analytic continuation of the orthogonal projections detects equality of the
positive flags. Chart dimensions may vary with the point of the resolution. -/
theorem horizontal_eqOn (ho : IsOpen U) (hc : _root_.IsPreconnected U)
    (hf : HorizontalInCharts F U) (hg : HorizontalInCharts G U)
    (hy : y ∈ U) (e : F =ᶠ[𝓝 y] G) : EqOn F G U := by
  let S := {w | F =ᶠ[𝓝 w] G}
  have hs : IsOpen S := isOpen_setOfPred_eventually_nhds
  suffices h : U ⊆ S from fun _ hz ↦ (show F =ᶠ[𝓝 _] G from h hz).self_of_nhds
  refine hc.subset_of_closure_inter_subset hs ⟨y, hy, e⟩ ?_
  rintro a ⟨ha, hau⟩
  obtain ⟨m, c, hac, _⟩ := hf a hau
  obtain ⟨r, hr, hsub⟩ := ball_inside c hac (ho.mem_nhds hau)
  let D := Metric.ball (c a) r
  have hn : c.source ∩ c ⁻¹' D ∈ 𝓝 a := inter_mem (c.open_source.mem_nhds hac)
    ((c.regAt hac).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨b, ⟨hb, hbd⟩, hbs⟩ := mem_closure_iff_nhds.mp ha _ hn
  have ht : Tendsto c.symm (𝓝 (c b)) (𝓝 b) := by
    simpa only [c.left_inv hb] using (c.symm_regAt (c.map_source hb)).continuousAt.tendsto
  have he : F ∘ c.symm =ᶠ[𝓝 (c b)] G ∘ c.symm :=
    (show F =ᶠ[𝓝 b] G from hbs).comp_tendsto ht
  have analytic {H : ρ.An s → Flag M} (hh : HorizontalInCharts H U) (i : ℤ) :
      AnalyticOnNhd ℝ (fun z ↦ (H (c.symm z)).P i) D :=
    fun _ hz ↦ Horizontal.analyticAt_P (F := H ∘ c.symm)
      (pull_chart hh c (hsub hz).1 (hsub hz).2) i
  change F =ᶠ[𝓝 a] G
  filter_upwards [hn] with w hw
  apply Flag.P_injective
  funext i
  have eq := (analytic hf i).eqOn_of_preconnected_of_eventuallyEq (analytic hg i)
    (convex_ball _ _).isPreconnected hbd (he.fun_comp (fun B ↦ B.P i)) hw.2
  simpa only [c.left_inv hw.1] using eq

private theorem moved_chart (hf : HorizontalInCharts F U) (g : Marking M) :
    HorizontalInCharts (fun z ↦ move g (F z)) U := by
  intro z hz
  obtain ⟨n, c, hc, hh⟩ := hf _ hz
  exact ⟨n, c, hc, move_horizontal (F := F ∘ c.symm) g hh⟩

/-- One marking change on the entire connected overlap, with no chosen transition
functions. Baire is used only on a ball in one of the source charts. -/
theorem overlap (ho : IsOpen U) (hc : _root_.IsConnected U)
    (hf : HorizontalInCharts F U) (hg : HorizontalInCharts G U)
    (he : ∀ z ∈ U, M.orbit (F z).fil = M.orbit (G z).fil) :
    ∃ g : Marking M, EqOn F (fun z ↦ move g (G z)) U := by
  obtain ⟨a, ha⟩ := hc.nonempty
  obtain ⟨m, c, hac, _⟩ := hf a ha
  obtain ⟨r, hr, hsub⟩ := ball_inside c hac (ho.mem_nhds ha)
  let D := Metric.ball (c a) r
  let d : D → ρ.An s := fun z ↦ c.symm z.val
  have hd (z : D) : d z ∈ U := (hsub z.property).2
  have cd : Continuous d := (c.continuousOn_symm.comp_continuous continuous_subtype_val
    (fun z ↦ (hsub z.property).1))
  let : Nonempty D := ⟨⟨_, Metric.mem_ball_self hr⟩⟩
  let : BaireSpace D := Metric.isOpen_ball.baireSpace
  let : Countable (Marking M) := countable_marking M
  let B (g : Marking M) (z : ρ.An s) := move g (G z)
  have pointwise (z : D) : ∃ g, F (d z) = B g (d z) := by
    apply move_of_orbit
    rw [← he _ (hd z)]
    exact orbit_self _
  have ident (g : Marking M) (hi : (interior {z : D | F (d z) = B g (d z)}).Nonempty) :
      F ∘ d = B g ∘ d := by
    obtain ⟨z, hz⟩ := hi
    have hzt := (hsub z.property).1
    have he : F =ᶠ[𝓝 (d z)] B g := by
      have ht : Tendsto c (𝓝 (d z)) (𝓝 z.val) := by
        simpa only [d, c.right_inv hzt] using (c.regAt (c.map_target hzt)).continuousAt.tendsto
      have hopen := Metric.isOpen_ball.isOpenMap_subtype_val.image_mem_nhds
        (mem_interior_iff_mem_nhds.mp hz)
      filter_upwards [ht hopen, c.eventually_left_inv (c.map_target hzt)] with w hw hw'
      obtain ⟨t, heq, ht'⟩ := hw
      have htw : d t = w := (congrArg c.symm ht').trans hw'
      exact htw ▸ (show F (d t) = B g (d t) from heq)
    exact funext fun w ↦ horizontal_eqOn ho hc.isPreconnected hf (moved_chart hg g) (hd z) he (hd w)
  obtain ⟨g, hgi⟩ := exists_chart_translate (F ∘ d) (fun g ↦ B g ∘ d)
    (hf.continuousOn.comp_continuous cd hd)
    (fun g ↦ (moved_chart hg g).continuousOn.comp_continuous cd hd) pointwise ident
  refine ⟨g, horizontal_eqOn ho hc.isPreconnected hf (moved_chart hg g) ha ?_⟩
  filter_upwards [c.eventually_left_inv hac, (c.regAt hac).continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ hr)] with z hz hzd
  simpa only [Function.comp_apply, d, B, hz] using congrFun hgi ⟨c z, hzd⟩

end Analytic

section Germs

/-- Only one local lift in some analytic chart at each point is required. -/
def LocalLifts (M : Model V) (obs : ρ.An s → Set (Fil V)) : Prop :=
  ∀ y, ∃ (n : ℕ) (c : Chart (ρ.An s) (Cn n)), y ∈ c.source ∧
    ∃ f : Cn n → Fil V, M.Lifts (obs ∘ c.symm) f (c y)

/-- All connected local lifts serve as indices. No choice of an atlas is part of the data. -/
structure Patch (M : Model V) (obs : ρ.An s → Set (Fil V)) where
  domain : Set (ρ.An s)
  flags : ρ.An s → Flag M
  isOpen : IsOpen domain
  connected : _root_.IsConnected domain
  horizontal : HorizontalInCharts flags domain
  projects : ∀ z ∈ domain, M.orbit (flags z).fil = obs z

variable {obs : ρ.An s → Set (Fil V)}

omit [FiniteDimensional ℂ V] in
/-- Raw `Model.Lifts` germs give arbitrarily small connected patches. -/
theorem LocalLifts.patch (h : LocalLifts M obs) (y : ρ.An s) {N : Set (ρ.An s)}
    (hn : N ∈ 𝓝 y) : ∃ i : Patch M obs, y ∈ i.domain ∧ i.domain ⊆ N := by
  classical
  obtain ⟨n, c, hy, f, hf⟩ := h y
  have hn' : N ∈ 𝓝 (c.symm (c y)) := by rwa [c.left_inv hy]
  have hh : ∀ᶠ z in 𝓝 (c y), z ∈ c.target ∧ c.symm z ∈ N ∧
      M.Positive (f z) ∧ Horizontal f z ∧ obs (c.symm z) = M.orbit (f z) :=
    (c.open_target.eventually_mem (c.map_source hy)).and
      (((c.symm_regAt (c.map_source hy)).continuousAt.eventually hn').and hf)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hh
  let D := Metric.ball (c y) r
  have hdt : D ⊆ c.target := fun z hz ↦ (hsub hz).1
  let W := c.symm '' D
  have hwo : IsOpen W := c.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    Metric.isOpen_ball hdt
  have hwy : y ∈ W := ⟨c y, Metric.mem_ball_self hr, c.left_inv hy⟩
  have hwc : _root_.IsConnected W := ⟨⟨y, hwy⟩, (convex_ball (c y) r).isPreconnected.image
    _ (c.continuousOn_symm.mono hdt)⟩
  let F (a : ρ.An s) : Flag M := if hp : M.Positive (f (c a)) then ⟨_, hp⟩ else
    ⟨_, hf.self_of_nhds.1⟩
  have he (z : Cn n) (hz : z ∈ D) : (F (c.symm z)).fil = f z := by
    simp only [F, c.right_inv (hdt hz), dite_eq_left (hsub hz).2.2.1]
  refine ⟨⟨W, F, hwo, hwc, ?_, ?_⟩, hwy, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨n, c, c.map_target (hdt hz), ?_⟩
    rw [c.right_inv (hdt hz)]
    apply (hsub hz).2.2.2.1.congr
    exact (Metric.isOpen_ball.eventually_mem hz).mono fun w hw ↦ (he w hw).symm
  · rintro _ ⟨z, hz, rfl⟩
    rw [he z hz, (hsub hz).2.2.2.2]
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2.1

def Patch.branch (i : Patch M obs) (g : Marking M) (z : ρ.An s) := move g (i.flags z)

private theorem Patch.horizontal_branch (i : Patch M obs) (g : Marking M) :
    HorizontalInCharts (i.branch g) i.domain := moved_chart i.horizontal g

omit [FiniteDimensional ℂ V] in
private theorem Patch.branch_orbit (i : Patch M obs) (g : Marking M) (z) (hz : z ∈ i.domain) :
    M.orbit (i.branch g z).fil = obs z := (move_orbit g _).trans (i.projects z hz)

/-- The projection of the space of positive flag germs is a covering. Only raw
local lifts were supplied, including at the points with nontrivial stabilizers. -/
theorem LocalLifts.covering (h : LocalLifts M obs) :
    IsCoveringMap (LiftGerm.Point.base : LiftGerm.Point (Patch.domain (M := M) (obs := obs))
      Patch.branch → ρ.An s) := by
  refine LiftGerm.covering (fun i ↦ i.isOpen) (fun y ↦ ?_) ?_ ?_
  · obtain ⟨i, hy, _⟩ := h.patch y univ_mem
    exact ⟨i, hy⟩
  · intro i j a y hi hj
    obtain ⟨k, hy, hsub⟩ := h.patch y ((i.isOpen.inter j.isOpen).mem_nhds ⟨hi, hj⟩)
    obtain ⟨g, he⟩ := overlap (F := i.branch a) (G := j.flags) k.isOpen k.connected
      (fun z hz ↦ i.horizontal_branch a z (hsub hz).1)
      (fun z hz ↦ j.horizontal z (hsub hz).2)
      (fun z hz ↦ (i.branch_orbit a z (hsub hz).1).trans (j.projects z (hsub hz).2).symm)
    exact ⟨g, (k.isOpen.eventually_mem hy).mono fun _ hz ↦ he hz⟩
  · intro i a b y hy he
    exact horizontal_eqOn i.isOpen i.connected.isPreconnected (i.horizontal_branch a)
      (i.horizontal_branch b) hy he

end Germs

section Compact

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Z → Y} {S : Set Y}

/-- A section of a local homeomorphism over a nonempty compact set extends to a
neighbourhood. Only the base of the local homeomorphism needs to be Hausdorff. -/
theorem extend_section [T2Space Y] (hf : IsLocalHomeomorph f) (hk : IsCompact S)
    (hn : S.Nonempty) (A : C(S, Z)) (ha : ∀ w, f (A w) = w.val) :
    ∃ U : Set Y, IsOpen U ∧ S ⊆ U ∧ ∃ t : Y → Z, ContinuousOn t U ∧
      (∀ w ∈ U, f (t w) = w) ∧ ∀ w : S, t w.val = A w := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hk
  let : Nonempty Z := hn.to_subtype.map A
  have inj : InjOn f (range A) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ he
    rw [ha, ha] at he
    exact congrArg A (Subtype.ext he)
  obtain ⟨T, ht, hsub, hi⟩ := inj.exists_isOpen_superset (isCompact_range A.continuous)
    (fun _ _ ↦ hf.continuous.continuousAt)
    (fun z _ ↦ isLocallyInjective_iff_nhds.mp hf.isLocallyInjective z)
  refine ⟨f '' T, hf.isOpenMap _ ht, fun w hw ↦ ⟨A ⟨w, hw⟩, hsub (mem_range_self _), ha _⟩,
    Function.invFunOn f T, (hf.isOpenMap.domRestrict ht).continuousOn_image_of_leftInvOn
      hi.leftInvOn_invFunOn, fun _ hw ↦ (surjOn_image f T).rightInvOn_invFunOn hw, fun w ↦ ?_⟩
  have h := hi.leftInvOn_invFunOn (hsub (mem_range_self w))
  rwa [ha] at h

/-- Triviality of the image of the fibre loops suffices for a section on the
fibre itself. No condition on neighbourhoods or on the dimension of `Y` occurs. -/
private theorem section_on_fibre [LocallyPathConnectedSpace S] (hc : _root_.IsPreconnected S)
    (hz : VanishingLoops S) (hf : IsCoveringMap f) (sur : Function.Surjective f) :
    ∃ A : C(S, Z), ∀ w, f (A w) = w.val := by
  obtain ⟨a, ha⟩ := hz
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp ⟨⟨a, a.property⟩, hc⟩
  let : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  let i : C(S, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨d, hd⟩ := sur a.val
  obtain ⟨A, ⟨_, hA⟩, _⟩ := hf.existsUnique_continuousMap_lifts_of_range_le
    (f := i) (a₀ := a) (e₀ := d) hd (by
      rintro _ ⟨γ, rfl⟩
      rw [show FundamentalGroup.map i a γ = 1 from ha γ]
      exact Subgroup.one_mem _)
  exact ⟨A, fun w ↦ congrFun hA w⟩

end Compact

section Evaluation

open LiftGerm

/-- Germs of the local positive flag lifts of `obs`. -/
abbrev FlagGerm (M : Model V) (obs : ρ.An s → Set (Fil V)) :=
  Point (Patch.domain (M := M) (obs := obs)) Patch.branch

variable {obs : ρ.An s → Set (Fil V)} {S : Set (ρ.An s)}

omit [FiniteDimensional ℂ V] in
private theorem LocalLifts.onto (h : LocalLifts M obs) :
    Function.Surjective (Point.base : FlagGerm M obs → ρ.An s) := by
  intro y
  obtain ⟨i, hy, _⟩ := h.patch y univ_mem
  exact ⟨sectionAt _ _ i 1 ⟨y, hy⟩, rfl⟩

omit [FiniteDimensional ℂ V] in
private theorem chart_of_germ {L : ρ.An s → Flag M} {y : ρ.An s}
    {i : Patch M obs} {g : Marking M} (hi : y ∈ i.domain)
    (hh : HorizontalInCharts (i.branch g) i.domain) (he : L =ᶠ[𝓝 y] i.branch g) :
    ∃ (m : ℕ) (c : Chart (ρ.An s) (Cn m)), y ∈ c.source ∧
      Horizontal (fun z ↦ (L (c.symm z)).fil) (c y) := by
  obtain ⟨m, c, hc, hhor⟩ := hh y hi
  have ht : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    simpa only [c.left_inv hc] using (c.symm_regAt (c.map_source hc)).continuousAt.tendsto
  exact ⟨m, c, hc, hhor.congr ((he.symm.comp_tendsto ht).fun_comp Flag.fil)⟩

/-- Evaluate a fibre section after extending it. The resulting flag agrees with
its prescribed *germ* at each point of the compact set, not just with its value. -/
theorem LocalLifts.continue_section [T2Space (ρ.An s)] (h : LocalLifts M obs)
    (hk : IsCompact S) (hn : S.Nonempty) (A : C(S, FlagGerm M obs))
    (ha : ∀ w, (A w).base = w.val) :
    ∃ U : Set (ρ.An s), IsOpen U ∧ S ⊆ U ∧ ∃ L : ρ.An s → Flag M,
      HorizontalInCharts L U ∧ (∀ y ∈ U, M.orbit (L y).fil = obs y) ∧
      ∀ w : S, ∀ (i : Patch M obs) (g : Marking M), A w ∈ sheet _ _ i g →
        L =ᶠ[𝓝 w.val] i.branch g := by
  obtain ⟨U, ho, hs, t, ht, he, hA⟩ := extend_section h.covering.isLocalHomeomorph hk hn A ha
  let L (y : ρ.An s) := (t y).germ.value
  have local_eq (y : ρ.An s) (hy : y ∈ U) (i : Patch M obs) (g : Marking M)
      (hyg : t y ∈ sheet _ _ i g) : L =ᶠ[𝓝 y] i.branch g := by
    have hc := ht.continuousAt (ho.mem_nhds hy)
    filter_upwards [ho.eventually_mem hy, hc.eventually ((sheet_open i g i.isOpen).eventually_mem hyg)]
      with z hz hzg
    exact (congrArg Germ.value hzg.2).trans (congrArg (i.branch g) (he z hz))
  have rep (y : ρ.An s) (hy : y ∈ U) : ∃ (i : Patch M obs) (g : Marking M),
      y ∈ i.domain ∧ L =ᶠ[𝓝 y] i.branch g := by
    obtain ⟨i, g, hi, hg⟩ := (t y).represented
    exact ⟨i, g, he y hy ▸ hi, local_eq y hy i g ⟨hi, hg⟩⟩
  refine ⟨U, ho, hs, L, ?_, ?_, fun w i g hw ↦ local_eq w.val (hs w.property) i g (hA w ▸ hw)⟩
  · intro y hy
    obtain ⟨i, g, hi, hg⟩ := rep y hy
    exact chart_of_germ hi (i.horizontal_branch g) hg
  · intro y hy
    obtain ⟨i, g, hi, hg⟩ := rep y hy
    rw [hg.self_of_nhds]
    exact i.branch_orbit g y hi

end Evaluation

section Descent

variable {period : π.An s → Set (Fil V)} {x : π.An s} {N : Set (π.An s)}

/-- A single-valued local representative on the singular base, tested on every
holomorphic plot. The lifting assertion is the germ predicate of `VHSDefs`. -/
structure Descended (period : π.An s → Set (Fil V)) (U : Set (π.An s))
    (B : π.An s → Flag M) : Prop where
  projects : ∀ b ∈ U, M.orbit (B b).fil = period b
  continuousOn : ContinuousOn B U
  holomorphic : ResolutionTest.PlotHolomorphic B U
  lifts : ∀ {m : ℕ} (φ : Cn m → π.An s) (a : Cn m), HolAt φ a → φ a ∈ U →
    M.Lifts (period ∘ φ) (fun z ↦ (B (φ z)).fil) a
  fibres : ∀ d, (U ∩ B ⁻¹' {d}).Finite ∧ _root_.IsDiscrete (U ∩ B ⁻¹' {d})

/-- The orbit fibres in the positive flag space are automatically countable. -/
theorem countable_orbit_fibre (M : Model V) (u : Set (Fil V)) :
    {D : Flag M | M.orbit D.fil = u}.Countable := by
  let : Countable (Marking M) := countable_marking M
  rcases ({D : Flag M | M.orbit D.fil = u}).eq_empty_or_nonempty with he | ⟨B, hB⟩
  · rw [he]; exact countable_empty
  refine (countable_range fun g : Marking M ↦ move g B).mono ?_
  intro D hD
  obtain ⟨g, hg⟩ := move_of_orbit (B := B) (C := D) (by
    rw [show M.orbit B.fil = u from hB, ← show M.orbit D.fil = u from hD]
    exact orbit_self _)
  exact ⟨g, hg.symm⟩

variable [CharZero K] [LocallyOfFiniteType π] [T2Space (ρ.An s)] [Surjective p]

/-- Descent from just a section over the exceptional fibre. No single-valued
lift on an open neighbourhood or analytic descent datum is required. -/
theorem exists_germ_of_section [IsProper p] (wp : p ≫ π = ρ)
    (h : LocalLifts M (period ∘ p.an wp)) (hn : N ∈ 𝓝 x)
    (hc : ∀ b ∈ N, _root_.IsPreconnected (p.an wp ⁻¹' {b}))
    (hfin : ∀ u, (N ∩ period ⁻¹' {u}).Finite)
    (A : C(↥(p.an wp ⁻¹' {x}), FlagGerm M (period ∘ p.an wp)))
    (ha : ∀ w, (A w).base = w.val) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ ∃ B : π.An s → Flag M,
      Descended period U B ∧ ∀ w, ∀ (i : Patch M (period ∘ p.an wp)) (g : Marking M),
        A w ∈ LiftGerm.sheet _ _ i g → B ∘ p.an wp =ᶠ[𝓝 w.val] i.branch g := by
  have hp := p.isProperMap_an (s := s) wp
  obtain ⟨y, hy⟩ := (p.mem_range_an wp x).mpr (p.surjective _)
  obtain ⟨T, ht, hs, L, hh, hq, he⟩ := h.continue_section (hp.isCompact_preimage isCompact_singleton)
    ⟨y, hy⟩ A ha
  obtain ⟨W, hw, hx, hsub⟩ := shrink_under_closed_map hp.isClosedMap ht hs
  let U := W ∩ interior N
  have ho : IsOpen U := hw.inter isOpen_interior
  have hu : U ⊆ N := inter_subset_right.trans interior_subset
  have hs' : p.an wp ⁻¹' U ⊆ T := (preimage_mono inter_subset_left).trans hsub
  obtain ⟨B, hb, hproj, hcont, hhol, hhor, hf⟩ := exists_period_descent wp ho
    (G := L) (fun z hz ↦ hh z (hs' hz)) (fun b hb ↦ hc b (hu hb)) period
    (fun D ↦ M.orbit D.fil) (fun {z} hz ↦ hq z (hs' hz))
    (fun b _ ↦ countable_orbit_fibre M (period b))
    (fun u ↦ (hfin u).subset (inter_subset_inter_left _ hu))
  have hxu : x ∈ U := ⟨hx, mem_interior_iff_mem_nhds.mpr hn⟩
  refine ⟨U, ho, hxu, hu, B, ⟨fun _ hb ↦ hproj hb, hcont, hhol, ?_, hf⟩, ?_⟩
  · intro m φ a hφ ha'
    filter_upwards [hφ.eventually, hφ.continuousAt.eventually (ho.eventually_mem ha')] with b hφb hb'
    exact ⟨(B (φ b)).pos, hhor φ b hφb hb', (hproj hb').symm⟩
  · intro w i g hg
    have hw' : w.val ∈ p.an wp ⁻¹' U := (preimage_mono (singleton_subset_iff.mpr hxu)) w.property
    exact EventuallyEq.trans (((ho.preimage hp.continuous).eventually_mem hw').mono
      fun _ hz ↦ hb hz) (he w i g hg)

/-- §6. The local lifts on the resolution and the vanishing of the images of the
loops of the one fibre give a local horizontal representative with finite discrete
fibres on the base. No section, lifting atlas, or translate is supplied. -/
theorem exists_period_germ [IsProjective p] (wp : p ≫ π = ρ)
    (h : LocalLifts M (period ∘ p.an wp)) (hn : N ∈ 𝓝 x)
    (hc : ∀ b ∈ N, _root_.IsPreconnected (p.an wp ⁻¹' {b}))
    (hfin : ∀ u, (N ∩ period ⁻¹' {u}).Finite)
    (hz : VanishingLoops (p.an wp ⁻¹' {x})) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ ∃ B : π.An s → Flag M,
      Descended period U B := by
  have := IsProjective.isProper p
  have := resolution_fibre_lpc p wp x
  obtain ⟨A, ha⟩ := section_on_fibre (hc x (mem_of_mem_nhds hn)) hz h.covering h.onto
  obtain ⟨U, ho, hx, hu, B, hd, _⟩ := exists_germ_of_section wp h hn hc hfin A ha
  exact ⟨U, ho, hx, hu, B, hd⟩

end Descent
