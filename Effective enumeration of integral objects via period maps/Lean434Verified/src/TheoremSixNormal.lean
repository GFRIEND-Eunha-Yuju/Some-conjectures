import TheoremSixApplication
import ResolutionNormal
import PeriodDomainInput

/-!
# §6, scalar extension on the base of the resolution

The analytic normality criterion only concerns scalar functions. It gives both
connected fibres (also when the dimensions of the components vary) and
holomorphicity at singular centres in the flag plot structure. The comparison
on fundamental groups is a separate input.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.Active Positive.PathGeneration
open Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
namespace Positive.TheoremSix
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- Variant of `ScalarRemovable.connected` with local continuous sections over
`R`. The separating function is locally constant there, so no manifold chart
on the total space or common dimension of the smooth components is needed. -/
theorem connected_of_section {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {m : ℕ} {e : X → Cn m} {R : Set X} {π : Y → X}
    (hn : ScalarRemovable e R) (he : Continuous e) (ho : IsOpen R) (hπ : IsProperMap π)
    (surj : Function.Surjective π)
    (hs : ∀ z ∈ R, ∃ r : X → Y, ContinuousAt r z ∧ π ∘ r =ᶠ[𝓝 z] id)
    (hi : InjOn π (π ⁻¹' R)) (hd : Dense (π ⁻¹' R)) (x : X) :
    _root_.IsConnected (π ⁻¹' {x}) := by
  classical
  choose s hsec using surj
  refine ⟨⟨s x, hsec x⟩, isPreconnected_closed_iff.mpr ?_⟩
  rintro P Q hP hQ cover ⟨a, ha⟩ ⟨b, hb⟩
  by_contra hempty
  have dis : Disjoint (π ⁻¹' {x} ∩ P) (π ⁻¹' {x} ∩ Q) :=
    disjoint_left.mpr (fun z hz hz' ↦ hempty ⟨z, hz.1, hz.2, hz'.2⟩)
  have hk := hπ.isCompact_preimage (isCompact_singleton (x := x))
  obtain ⟨V, W, hv, hw, hp, hq, hvw⟩ := SeparatedNhds.of_isCompact_isCompact
    (hk.inter_right hP) (hk.inter_right hQ) dis
  obtain ⟨N, hN, hx, hsub⟩ := shrink_under_closed_map hπ.isClosedMap (hv.union hw)
    (show π ⁻¹' {x} ⊆ V ∪ W from fun z hz ↦ (cover hz).imp (fun h ↦ hp ⟨hz, h⟩) (fun h ↦ hq ⟨hz, h⟩))
  let u (y : Y) : ℂ := if y ∈ V then 0 else 1
  have left (y : Y) (hy : y ∈ V) : u y = 0 := by simp [u, hy]
  have right (y : Y) (hy : y ∈ W) : u y = 1 := by
    simp [u, show y ∉ V from fun h ↦ disjoint_left.mp hvw h hy]
  have inv (y : Y) (hy : π y ∈ R) : s (π y) = y :=
    hi (show π (s (π y)) ∈ R by rwa [hsec]) hy (hsec _)
  obtain ⟨f, hf, hfe⟩ := hn x (u ∘ s) 1 (by
    filter_upwards [hN.mem_nhds hx] with z hz hzR
    obtain ⟨r, hreg, er⟩ := hs z hzR
    have es : s =ᶠ[𝓝 z] r := by
      have rseq : ∀ᶠ w in 𝓝 z, π (r w) = w := er
      filter_upwards [rseq, ho.mem_nhds hzR] with w h hw'
      exact hi (show π (s w) ∈ R by rwa [hsec]) (show π (r w) ∈ R by rwa [h]) ((hsec _).trans h.symm)
    have cs : ContinuousAt s z := hreg.congr es.symm
    rcases hsub (show π (s z) ∈ N by rwa [hsec]) with h | h
    · exact ⟨by simp [left _ h], fun _ ↦ 0, contMDiffAt_const,
        (cs.eventually (hv.eventually_mem h)).mono fun _ ht ↦ left _ ht⟩
    · exact ⟨by simp [right _ h], fun _ ↦ 1, contMDiffAt_const,
        (cs.eventually (hw.eventually_mem h)).mono fun _ ht ↦ right _ ht⟩)
  have value (y : Y) (hy : π y = x) (c : ℂ) (hc : ∀ᶠ z in 𝓝 y, u z = c) : c = f (e x) := by
    have ht : Tendsto π (𝓝 y) (𝓝 x) := hy ▸ hπ.continuous.continuousAt
    apply tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds
      (hf.continuousAt.tendsto.comp (he.continuousAt.tendsto.comp ht))
    refine (mem_closure_iff_frequently.mp (hd y)).mp ?_
    filter_upwards [hc, ht.eventually hfe] with z hz heq hzR
    exact hz.symm.trans ((congrArg u (inv z hzR)).symm.trans (heq hzR))
  exact zero_ne_one ((value a ha.1 0 ((hv.eventually_mem (hp ha)).mono left)).trans
    (value b hb.1 1 ((hw.eventually_mem (hq hb)).mono right)).symm)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}
section Analytic
variable {K : Type} [Field K] {A I : Scheme.{0}} {π : A ⟶ Sp K} {s : (Sp K).pt ℂ}
    {m : ℕ} {e : π.An s → Cn m} {R : Set (π.An s)}

/-- Test only via holomorphic parametrizations on the dense regular open.
Extend each scalar coordinate of a flag chart and use the initial plots. -/
theorem flag_hol_of_removable (he : Ambient e R) (hr : Dense R) (hn : ScalarRemovable e R)
    {U : Set (π.An s)} (ho : IsOpen U) {B : π.An s → Flag M} (hc : ContinuousOn B U)
    (ht : ∀ {n : ℕ} (φ : Cn n → π.An s) (t : Cn n), HolAt φ t → φ t ∈ U → φ t ∈ R →
      HolAt (B ∘ φ) t) {x : π.An s} (hx : x ∈ U) : HolAt B x := by
  apply regAt_initial (T := fun _ : FlagProbe M ↦ ℂ) (k := .hol) flagProbe flagDomain
  filter_upwards [ho.eventually_mem hx] with y hy
  refine ⟨hc.continuousAt (ho.mem_nhds hy), ?_⟩
  intro i hi
  let W := U ∩ B ⁻¹' i.1.hood
  have hw : IsOpen W := hc.isOpen_inter_preimage ho i.1.open_hood
  have cw : ContinuousOn (flagProbe i ∘ B) W := by
    intro z hz
    exact ((flag_probe_hol i hz.2).continuousAt.comp
      (hc.continuousAt (ho.mem_nhds hz.1))).continuousWithinAt
  have reg : ∀ z ∈ W, z ∈ R → AmbientGerm ℂ e (flagProbe i ∘ B) z := by
    intro z hz hzR
    obtain ⟨r, hreg, er⟩ := (he.immersive z hzR).exists_retract
    have eq : r (e z) = z := er.self_of_nhds
    have hF := ht r (e z) hreg (by rw [eq]; exact hz.1) (by rwa [eq])
    have hf : HolAt (flagProbe i ∘ B ∘ r) (e z) :=
      (flag_probe_hol i (F := (B ∘ r) (e z)) (by rw [Function.comp_apply, eq]; exact hz.2)).comp hF
    exact ⟨_, contMDiffAt_iff_contDiffAt.mpr hf.analyticAt.contDiffAt,
      (er.fun_comp (flagProbe i ∘ B)).symm⟩
  obtain ⟨v,hv,hv'⟩ := hn.map_germ (F := ℂ) he.embed.continuous hr hw cw reg (x := y) ⟨hy,hi⟩
  exact ((holAt_iff.mpr (contMDiffAt_iff_contDiffAt.mp hv).analyticAt).comp (he.hol y)).congr hv'.symm

theorem tests_of_removable {π : A ⟶ Sp ℂ} [LocallyOfFinitePresentation π]
    {s : (Sp ℂ).pt ℂ} {e : π.An s → Cn m} {R : Set (π.An s)} {period : π.An s → Set (Fil V)}
    (he : Ambient e R) (hr : Dense R) (hn : ScalarRemovable e R) :
    SingularTests M period := by
  intro U B ho hb y hy _ n φ t eφ hφ
  have hB : HolAt B y := flag_hol_of_removable he hr hn ho hb.continuousOn
    (fun ψ a hψ ha _ ↦ flag_horizontal_hol (F := B ∘ ψ)
      ((hb.lifts ψ a hψ ha).mono fun _ hz ↦ hz.2.1)) hy
  exact (show HolAt B (φ t) by rwa [eφ]).smoothAt.comp hφ

variable [LocallyOfFiniteType π] {i : I ⟶ A} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ A}

theorem resolution_connected (hp : P.Resolves i π p) (hd : DenseRange i)
    (he : Continuous e) (hn : ScalarRemovable e (locus i π s)) (x : π.An s) :
    _root_.IsConnected (p.an hp.over ⁻¹' {x}) := by
  have := IsQuasiProjective.isSeparated P.π
  obtain ⟨ho,_,hm,surj,inj,d⟩ := analytic_resolution hp s hd
  refine connected_of_section hn he ho hm surj ?_ inj d x
  intro z hz
  obtain ⟨r,h,eq⟩ := inverse_on_open hp s z hz
  exact ⟨r,h.continuousAt,eq⟩

/-- The part of the fundamental-group comparison used at exceptional fibres. -/
def ExceptionalPi (hp : P.Resolves i π p) (s : (Sp K).pt ℂ) : Prop :=
  ∀ x ∉ locus i π s, ∃ y : ↥(p.an hp.over ⁻¹' {x}), Function.Injective
    (FundamentalGroup.map (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s)) y.val)

theorem comparison_of_removable (hp : P.Resolves i π p) (hd : DenseRange i)
    (he : Continuous e) (hn : ScalarRemovable e (locus i π s)) (hπ : ExceptionalPi hp s) :
    ExceptionalComparison i hp.over s := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  intro x hx
  exact ⟨(FibreNerve.connected_fibre_iff p hp.over x).mp (resolution_connected hp hd he hn x), hπ x hx⟩
end Analytic

section Application
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (Fil V)}
    {I : Scheme.{0}} {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {m : ℕ} {e : J.reduced.obj.ratPt → Cn m}

/-- A sufficient geometric test on the chosen immersion. Only points away from
its regular open require the local ring and finite projection criterion. -/
theorem normal_comparison (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
    (he : Ambient e (locus i J.reduced.obj.π (Sp.pt (.id ℂ))))
    (hn : ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)),
      NormalProjectionAt he.embed.continuous (locus i J.reduced.obj.π (Sp.pt (.id ℂ))) x)
    (hπ : ExceptionalPi hp (Sp.pt (.id ℂ))) :
    ExceptionalComparison i hp.over (Sp.pt (.id ℂ)) ∧ SingularTests M (period ∘ J.objPoints) := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have extn := scalarRemovable_normal he.embed.continuous hn
  exact ⟨comparison_of_removable hp hd he.embed.continuous extn hπ,
    tests_of_removable he (analytic_resolution hp (Sp.pt (.id ℂ)) hd).2.1 extn⟩

/-- Input to `Positive.Output.PlaceClasses.theorem_6_1`. The section estimate
is for the single system selected from the descended lifts. -/
theorem input_of_normal (h : Original J period) (hd : DenseRange i)
    (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (he : Ambient e (locus i J.reduced.obj.π (Sp.pt (.id ℂ))))
    (hn : ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)),
      NormalProjectionAt he.embed.continuous (locus i J.reduced.obj.π (Sp.pt (.id ℂ))) x)
    (hπ : ExceptionalPi hp (Sp.pt (.id ℂ)))
    (est : let a := normal_comparison (period := period) (M := M) hp hd he hn hπ
           FibreEstimates (Marking M) V J
             (chosen h (klt_descent hp hd a.1 h.reduction.finite hl) a.2)) : Input J := by
  have a := normal_comparison (period := period) (M := M) hp hd he hn hπ
  exact .mk h (.klt i hd hp hl a.1 a.2 est)
end Application

/-! ## Keeping the countable group in Definition 1.2

Work with orbits of flags under the given action throughout. The argument
for `ResolutionGerms.overlap` uses only countability and preservation of
horizontality. In particular no relation between the group and `M.Λ` is used.
-/
namespace Prescribed
open FlagIsometry
variable {Γ : Type} [Group Γ] {K : Type} [Field K] {Y : Scheme.{0}} {ρ : Y ⟶ Sp K}
    {s : (Sp K).pt ℂ} {U : Set (ρ.An s)} {F G : ρ.An s → Flag M} {y : ρ.An s}

/-- The only compatibility with the action needed for continuation. -/
def Translates (Γ : Type) [Group Γ] (M : Model V) [MulAction Γ (Flag M)] : Prop :=
  ∀ (g : Γ) {n : ℕ} (B : Cn n → Flag M) (a : Cn n), Horizontal (fun z ↦ (B z).fil) a →
    Horizontal (fun z ↦ (g • B z).fil) a

/-- Carry a horizontal section and its differential through the linear isometry. -/
theorem translates_action (r : Γ →* (V ≃ₗ[ℂ] V))
    (iso : ∀ (k : Γ) u v, M.h (r k u) (r k v) = M.h u v) :
    letI := action r iso
    Translates Γ M := by
  let := action r iso
  intro g n B a h
  let e := r g
  constructor
  · intro i
    have rank (z : Cn n) : Module.finrank ℂ ((g • B z).fil i) = Module.finrank ℂ ((B z).fil i) :=
      (e.submoduleMap ((B z).fil i)).finrank_eq.symm
    exact (h.rank i).mono fun z hz ↦ by rw [rank, rank]; exact hz
  · intro i v hv
    obtain ⟨w,rfl⟩ := e.surjective v
    obtain ⟨t,ht,hw,hd⟩ := h.lift i w ((mem_action r iso g (B a) i w).mp hv)
    refine ⟨e ∘ t, ⟨(e.toContinuousLinearEquiv.analyticAt _).comp ht.hol,
      ht.mem.mono fun z hz ↦ (mem_action r iso g (B z) i _).mpr hz⟩, congrArg e hw, fun u ↦ ?_⟩
    have he : fderiv ℂ (e ∘ t) a u = e (fderiv ℂ t a u) := DFunLike.congr_fun
      (e.toContinuousLinearEquiv.hasFDerivAt.comp a ht.hol.differentiableAt.hasFDerivAt).fderiv u
    rw [he]
    exact (mem_action r iso g (B a) _ _).mpr (hd u)

variable [MulAction Γ (Flag M)]

omit [FiniteDimensional ℂ V] in
theorem translate (hm : Translates Γ M) (hf : HorizontalInCharts F U) (g : Γ) :
    HorizontalInCharts (fun z ↦ g • F z) U := by
  intro z hz
  obtain ⟨n, c, hc, hh⟩ := hf _ hz
  exact ⟨n, c, hc, hm g (F ∘ c.symm) _ hh⟩

private theorem ball_inside {n : ℕ} (c : Chart (ρ.An s) (Cn n)) (hy : y ∈ c.source)
    (hu : U ∈ 𝓝 y) : ∃ r > 0, Metric.ball (c y) r ⊆ c.target ∩ c.symm ⁻¹' U := by
  have h : U ∈ 𝓝 (c.symm (c y)) := by rwa [c.left_inv hy]
  exact Metric.mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds (c.map_source hy))
    ((c.symm_regAt (c.map_source hy)).continuousAt.preimage_mem_nhds h))

/-- A single element works on the connected overlap even when stabilizers vary. -/
theorem overlap [Countable Γ] (hm : Translates Γ M) (ho : IsOpen U) (hc : _root_.IsConnected U)
    (hf : HorizontalInCharts F U) (hg : HorizontalInCharts G U)
    (he : ∀ z ∈ U, MulAction.orbit Γ (F z) = MulAction.orbit Γ (G z)) :
    ∃ g : Γ, EqOn F (fun z ↦ g • G z) U := by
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
  let B (g : Γ) (z : ρ.An s) := g • G z
  have pointwise (z : D) : ∃ g, F (d z) = B g (d z) := by
    obtain ⟨g, eg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp (he _ (hd z)))
    exact ⟨g, eg.symm⟩
  have ident (g : Γ) (hi : (interior {z : D | F (d z) = B g (d z)}).Nonempty) :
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
    exact funext fun w ↦ horizontal_eqOn ho hc.isPreconnected hf (translate hm hg g) (hd z) he (hd w)
  obtain ⟨g, hgi⟩ := exists_chart_translate (F ∘ d) (fun g ↦ B g ∘ d)
    (hf.continuousOn.comp_continuous cd hd)
    (fun g ↦ (translate hm hg g).continuousOn.comp_continuous cd hd) pointwise ident
  refine ⟨g, horizontal_eqOn ho hc.isPreconnected hf (translate hm hg g) ha ?_⟩
  filter_upwards [c.eventually_left_inv hac, (c.regAt hac).continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ hr)] with z hz hzd
  simpa only [Function.comp_apply, d, B, hz] using congrFun hgi ⟨c z, hzd⟩

/-- Actual local horizontal flags on the resolution, with the prescribed
orbit at every point. No compatibility functions or connectedness required. -/
def Lifts (Γ : Type) [Group Γ] {M : Model V} [MulAction Γ (Flag M)]
    (obs : ρ.An s → Set (Flag M)) : Prop :=
  ∀ y, ∃ W : Set (ρ.An s), IsOpen W ∧ y ∈ W ∧ ∃ B : ρ.An s → Flag M,
    HorizontalInCharts B W ∧ ∀ z ∈ W, MulAction.orbit Γ (B z) = obs z

open Q478.Res.LiftGerm
variable {obs : ρ.An s → Set (Flag M)}

/-- A stabilizer may act nontrivially away from the period image. Each
individual element only has to fix nearby observed values, with its own
neighbourhood. This is automatic at a value with trivial stabilizer. -/
def FixedNear {T E : Type} [TopologicalSpace T] (Γ : Type) [Group Γ] [MulAction Γ E]
    (q : T → Set E) (x : T) (F : E) : Prop :=
  F ∈ q x ∧ ∀ g : Γ, g • F = F → ∀ᶠ z in 𝓝 x, ∀ B ∈ q z, g • B = B

section Stabilizer
variable {T E : Type} [TopologicalSpace T] [MulAction Γ E] {q : T → Set E} {x : T} {a : E}

theorem FixedNear.of_free (ha : a ∈ q x) (h : ∀ g : Γ, g • a = a → g = 1) :
    FixedNear Γ q x a := by
  refine ⟨ha,fun g hg ↦ ?_⟩
  rw [h g hg]
  exact Eventually.of_forall fun _ B _ ↦ one_smul Γ B

theorem FixedNear.pull {Z : Type} [TopologicalSpace Z] {f : Z → T} {z : Z}
    (h : FixedNear Γ q x a) (hc : ContinuousAt f z) (he : f z = x) :
    FixedNear Γ (q ∘ f) z a := by
  subst x
  exact ⟨h.1,fun g hg ↦ hc.eventually (h.2 g hg)⟩
end Stabilizer

/-- A continuous map to a Hausdorff space with countable image on a
neighbourhood in a compact, locally connected fibre is locally constant there.
Compact connected closures avoid any metrizability assumption on the target. -/
private theorem constant_near {T E : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [LocallyConnectedSpace T] [TopologicalSpace E] [T2Space E] {x : T} {f : T → E}
    {N : Set T} (hn : N ∈ 𝓝 x) (hc : ContinuousOn f N) (hct : (f '' N).Countable) :
    ∀ᶠ z in 𝓝 x, f z = f x := by
  obtain ⟨K,hk,hcl,hkn⟩ := exists_mem_nhds_isClosed_subset hn
  obtain ⟨U,⟨ho,hx,hu⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hk
  have sub := (closure_minimal hs hcl).trans hkn
  let L := f '' closure U
  have cp : IsCompact L := isClosed_closure.isCompact.image_of_continuousOn (hc.mono sub)
  have con : _root_.IsPreconnected L := hu.isPreconnected.closure.image f (hc.mono sub)
  have : CompactSpace L := isCompact_iff_compactSpace.mp cp
  have : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp con
  have : Countable L := (hct.mono (image_mono sub)).to_subtype
  filter_upwards [ho.eventually_mem hx] with z hz
  let v (t) (ht : t ∈ U) : L := ⟨f t,mem_image_of_mem f (subset_closure ht)⟩
  suffices v z hz = v x hx from congrArg Subtype.val this
  by_contra hne
  obtain ⟨u,hc',hd⟩ := separatesPoints_continuous_of_t35Space hne
  exact hd (Q478.Res.countableConnectedImage isPreconnected_univ (show Continuous u from hc')
    ((countable_range u).mono (image_subset_range _ _))
    (mem_image_of_mem u (mem_univ _)) (mem_image_of_mem u (mem_univ _)))

/-- With the value prescribed at a contracted fibre, its stabilizer condition
makes the normalized germs unique on overlaps and hence gives a section of
the germ covering on the fibre. No loop information is used. -/
theorem section_normalized [Countable Γ] [T2Space (ρ.An s)]
    [LocallyConnectedSpace (ρ.An s)] (hm : Translates Γ M)
    {S : Set (ρ.An s)} [LocallyPathConnectedSpace S] (hk : IsCompact S)
    {R : ρ.An s → Set (ρ.An s)} {b : ρ.An s → Γ → ρ.An s → Flag M}
    (ro : ∀ i, IsOpen (R i)) (ri : ∀ i, i ∈ R i)
    (bh : ∀ i g, HorizontalInCharts (b i g) (R i))
    (bq : ∀ i g z, z ∈ R i → MulAction.orbit Γ (b i g z) = obs z)
    (tr : ∀ i g, b i g i = g • b i 1 i)
    {a : Flag M} (ha : ∀ y ∈ S, FixedNear Γ obs y a) :
    ∃ A : C(S, Point R b), ∀ w, (A w).base = w.val := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hk
  have pick (y : S) : ∃ g : Γ, b y.val g y.val = a := by
    have h := (ha y.val y.property).1
    rw [← bq y.val 1 y.val (ri _)] at h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    exact ⟨g,(tr _ _).trans hg⟩
  choose g hg using pick
  let A (y : S) := sectionAt R b y.val (g y) ⟨y.val,ri _⟩
  refine ⟨⟨A,?_⟩,fun _ ↦ rfl⟩
  refine continuous_def.mpr fun O hO ↦ isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
  let i := y.val
  let N := (Subtype.val : S → ρ.An s) ⁻¹' R i
  have hn : N ∈ 𝓝 y := continuous_subtype_val.continuousAt.preimage_mem_nhds ((ro i).mem_nhds (ri i))
  let F := b i (g y)
  have cnt : ((F ∘ Subtype.val) '' N).Countable := by
    apply (Set.countable_range fun k : Γ ↦ k • a).mono
    rintro _ ⟨t,ht,rfl⟩
    have ht' := (ha t.val t.property).1
    rw [← bq i (g y) t.val ht] at ht'
    obtain ⟨k,hk'⟩ := MulAction.mem_orbit_iff.mp ht'
    exact ⟨k⁻¹,(congrArg (k⁻¹ • ·) hk'.symm).trans (inv_smul_smul k _)⟩
  have const := constant_near hn ((bh i (g y)).continuousOn.comp continuous_subtype_val.continuousOn
    (show MapsTo (Subtype.val : S → ρ.An s) N (R i) from fun _ h ↦ h)) cnt
  have op := LiftGerm.open_iff.mp hO i (g y)
  have atY : y.val ∈ Subtype.val '' (sectionAt R b i (g y) ⁻¹' O) := ⟨⟨_,ri i⟩,hy,rfl⟩
  filter_upwards [const,continuous_subtype_val.continuousAt.eventually
    (((ro i).isOpenMap_subtype_val _ op).eventually_mem atY)] with z he hz
  obtain ⟨⟨w,hw⟩,hwO,ez⟩ := hz
  change w = z.val at ez
  subst w
  obtain ⟨D,⟨hD,hzD,cD⟩,sd⟩ := (LocallyConnectedSpace.open_connected_basis z.val).mem_iff.mp
    (((ro z.val).inter (ro i)).mem_nhds ⟨ri _,hw⟩)
  obtain ⟨k,ek⟩ := overlap (F := b z.val (g z)) (G := F) hm hD cD
    (fun t ht ↦ bh _ _ t (sd ht).1) (fun t ht ↦ bh _ _ t (sd ht).2)
    (fun t ht ↦ (bq _ _ t (sd ht).1).trans (bq _ _ t (sd ht).2).symm)
  have hez : F z.val = a := he.trans (hg y)
  have fix : k • a = a := (congrArg (k • ·) hez.symm).trans ((ek hzD).symm.trans (hg z))
  have eq : b z.val (g z) =ᶠ[𝓝 z.val] F := by
    filter_upwards [hD.eventually_mem hzD,(ha z.val z.property).2 k fix] with t ht hf
    refine (ek ht).trans (hf _ ?_)
    rw [← bq i (g y) t (sd ht).2]
    exact MulAction.mem_orbit_self _
  have same : A z = sectionAt R b i (g y) ⟨z.val,hw⟩ :=
    sheet_inj i (g y) ⟨hw,Germ.coe_eq.mpr eq⟩ ⟨hw,rfl⟩ rfl
  exact show A z ∈ O from same.symm ▸ (show sectionAt R b i (g y) ⟨z.val,hw⟩ ∈ O from hwO)

/-- Continue lifts on a neighbourhood of a compact fibre. All translates use
`Γ` itself. A connected component of each domain suffices for germ rigidity. -/
theorem continue_fibre [Smooth ρ] [Countable Γ] [T2Space (ρ.An s)]
    (hm : Translates Γ M) (h : Lifts Γ obs) {S : Set (ρ.An s)}
    [LocallyPathConnectedSpace S] (hk : IsCompact S) (hc : _root_.IsConnected S)
    (hz : VanishingLoops S) :
    ∃ U : Set (ρ.An s), IsOpen U ∧ S ⊆ U ∧ ∃ L : ρ.An s → Flag M,
      HorizontalInCharts L U ∧ ∀ y ∈ U, MulAction.orbit Γ (L y) = obs y := by
  let := smooth_lpc ρ s
  choose W ho hi B hh hq using h
  let R (i : ρ.An s) := connectedComponentIn (W i) i
  have ro (i) : IsOpen (R i) := (ho i).connectedComponentIn
  have ri (i) : i ∈ R i := mem_connectedComponentIn (hi i)
  have sub (i) : R i ⊆ W i := connectedComponentIn_subset _ _
  let b (i : ρ.An s) (g : Γ) (z : ρ.An s) := g • B i z
  have bh (i) (g : Γ) : HorizontalInCharts (b i g) (R i) :=
    translate hm (fun z h ↦ hh i z (sub i h)) g
  have bq (i) (g : Γ) (z) (h : z ∈ R i) : MulAction.orbit Γ (b i g z) = obs z :=
    (MulAction.orbit_smul g _).trans (hq i z (sub i h))
  let f := (Point.base : Point R b → ρ.An s)
  have cov : IsCoveringMap f := by
    refine Q478.Res.LiftGerm.covering ro (fun y ↦ ⟨y,ri y⟩) ?_ ?_
    · intro i j a y hy hj
      obtain ⟨D,⟨hD,hyD,cD⟩,sd⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
        (((ro i).inter (ro j)).mem_nhds ⟨hy,hj⟩)
      obtain ⟨g,eg⟩ := overlap (F := b i a) (G := B j) hm hD cD
        (fun z hz ↦ bh i a z (sd hz).1) (fun z hz ↦ hh j z (sub j (sd hz).2))
        (fun z hz ↦ (bq i a z (sd hz).1).trans (hq j z (sub j (sd hz).2)).symm)
      exact ⟨g,(hD.eventually_mem hyD).mono fun _ hw ↦ eg hw⟩
    · intro i a c y hy he
      exact horizontal_eqOn (ro i) isPreconnected_connectedComponentIn (bh i a) (bh i c) hy he
  obtain ⟨a, ha⟩ := hz
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc
  let : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  let j : C(S, ρ.An s) := ⟨Subtype.val, continuous_subtype_val⟩
  let d := sectionAt R b a.val 1 ⟨a.val, ri _⟩
  obtain ⟨A, ⟨_, hA⟩, _⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
    (f := j) (a₀ := a) (e₀ := d) rfl (by
      rintro _ ⟨γ, rfl⟩
      rw [show FundamentalGroup.map j a γ = 1 from ha γ]
      exact Subgroup.one_mem _)
  obtain ⟨U,hu,hs,t,ht,he,_⟩ := extend_section cov.isLocalHomeomorph hk hc.nonempty A
    (fun w ↦ congrFun hA w)
  let L (y : ρ.An s) := (t y).germ.value
  have rep (y) (hy : y ∈ U) : ∃ i g, y ∈ R i ∧ L =ᶠ[𝓝 y] b i g := by
    obtain ⟨i,g,hyi,hg⟩ := (t y).represented
    refine ⟨i,g,he y hy ▸ hyi,?_⟩
    have ht' := ht.continuousAt (hu.mem_nhds hy)
    have hy' : t y ∈ sheet R b i g := ⟨hyi,hg⟩
    filter_upwards [hu.eventually_mem hy, ht'.eventually ((sheet_open i g (ro i)).eventually_mem hy')]
      with z hz hzg
    exact (congrArg Germ.value hzg.2).trans (congrArg (b i g) (he z hz))
  refine ⟨U,hu,hs,L,?_,?_⟩
  · intro y hy
    obtain ⟨i,g,hyi,hg⟩ := rep y hy
    obtain ⟨m,c,hc',hhor⟩ := bh i g y hyi
    have ht' : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
      simpa only [c.left_inv hc'] using (c.symm_regAt (c.map_source hc')).continuousAt.tendsto
    exact ⟨m,c,hc',hhor.congr ((hg.symm.comp_tendsto ht').fun_comp Flag.fil)⟩
  · intro y hy
    obtain ⟨i,g,hyi,hg⟩ := rep y hy
    rw [hg.self_of_nhds]
    exact bq i g y hyi

section Descent
variable [Countable Γ] [CharZero K] {X I : Scheme.{0}} {π : X ⟶ Sp K}
    [LocallyOfFiniteType π] {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {m : ℕ} {e : π.An s → Cn m} {period : π.An s → Set (Flag M)}

omit [FiniteDimensional ℂ V] [CharZero K] in
theorem orbit_fibre (Γ : Type) [Group Γ] [Countable Γ] [MulAction Γ (Flag M)] (d : Set (Flag M)) :
    (MulAction.orbit Γ ⁻¹' {d}).Countable := by
  rcases (MulAction.orbit Γ ⁻¹' {d}).eq_empty_or_nonempty with h | ⟨z,hz⟩
  · rw [h]; exact countable_empty
  apply (Set.countable_range fun g : Γ ↦ g • z).mono
  intro y hy
  exact MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp
    ((show MulAction.orbit Γ y = d from hy).trans (show MulAction.orbit Γ z = d from hz).symm))

/-- Descent through the given orbit map. Only the image of loops contained in
an exceptional fibre needs to be trivial. On the ordinary open this is proved. -/
theorem descent (hm : Translates Γ M) (hp : P.Resolves i π p) (hd : DenseRange i)
    (he : Ambient e (locus i π s)) (hn : ScalarRemovable e (locus i π s))
    (hz : ∀ x ∉ locus i π s, VanishingLoops (p.an hp.over ⁻¹' {x}))
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (hl : Lifts Γ (period ∘ p.an hp.over))
    (x : π.An s) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ ∃ B : π.An s → Flag M,
      (∀ z ∈ U, MulAction.orbit Γ (B z) = period z) ∧ (∀ z ∈ U, HolAt B z) ∧
      (∀ {n : ℕ} (φ : Cn n → π.An s) (a : Cn n), HolAt φ a → φ a ∈ U →
        Horizontal (fun w ↦ (B (φ w)).fil) a) ∧
      ∀ d, (U ∩ B ⁻¹' {d}).Finite ∧ _root_.IsDiscrete (U ∩ B ⁻¹' {d}) := by
  have := hp.projective
  have := IsProjective.isProper p
  have := surjective_of_resolves hp hd
  have := IsQuasiProjective.isSeparated P.π
  have := resolution_fibre_lpc p hp.over x
  have hc := resolution_connected hp hd he.embed.continuous hn
  have hs := p.isProperMap_an (s := s) hp.over
  have hv : VanishingLoops (p.an hp.over ⁻¹' {x}) := by
    by_cases hx : x ∈ locus i π s
    · exact loops_on_open hp hd hx
    exact hz x hx
  obtain ⟨T,ht,hsub,L,hL,hq⟩ := continue_fibre hm hl
    (hs.isCompact_preimage isCompact_singleton) (hc x) hv
  obtain ⟨U,ho,hx,hu⟩ := shrink_under_closed_map hs.isClosedMap ht hsub
  obtain ⟨B,_,proj,cont,_,hor,fin⟩ := exists_period_descent hp.over ho
    (G := L) (fun z h ↦ hL z (hu h)) (fun z _ ↦ (hc z).isPreconnected) period
    (MulAction.orbit Γ) (fun {z} h ↦ hq z (hu h)) (fun z _ ↦ orbit_fibre Γ (period z))
    (fun d ↦ (hf d).subset inter_subset_right)
  refine ⟨U,ho,hx,B,fun _ hy ↦ proj hy,?_,hor,fin⟩
  intro z hzu
  refine flag_hol_of_removable he (analytic_resolution hp s hd).2.1 hn ho cont ?_ hzu
  intro n φ a hφ ha _
  apply flag_horizontal_hol (F := B ∘ φ)
  filter_upwards [hφ.eventually, hφ.continuousAt.eventually (ho.eventually_mem ha)] with w hw hw'
  exact hor φ w hw hw'
end Descent
end Prescribed

/-! ## The pure period domain and original orbit space of Definition 1.2 -/
namespace Pure
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
variable {W : Type} [AddCommGroup W] [Module ℝ W] (D : Data W)
    (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries D.Q)
    {K : Type} [Field K] {Y : Scheme.{0}} {ρ : Y ⟶ Sp K} {s : (Sp K).pt ℂ}

/-- A local holomorphic map to the fixed domain in an analytic coordinate
chart at each point of the smooth resolution. The derivative test quantifies
over all local sections. Neither discrete fibres upstairs nor choices on
overlaps are imposed. -/
def AfterResolution (obs : ρ.An s → Set (D.Domain b)) : Prop :=
  letI := D.domainAction b Γ hΓ
  ∀ y, ∃ (n : ℕ) (c : Analytic.Chart (ρ.An s) (Cn n)), y ∈ c.source ∧
    ∃ B : Cn n → D.Domain b, ∀ᶠ z in 𝓝 (c y), HolAt B z ∧
      HorizontalAt (fun w ↦ (B w).val.fil) z ∧ MulAction.orbit Γ (B z) = obs (c.symm z)

/-- Forgetting the pure subtype preserves exactly the orbit of the given
real subgroup. The marking chosen internally in `D.model` plays no role. -/
theorem forget_orbit (x : D.Domain b) :
    letI := D.domainAction b Γ hΓ
    letI := D.flagAction b Γ hΓ
    Subtype.val '' (MulAction.orbit Γ x) = MulAction.orbit Γ x.val := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hy
    exact MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩
  · intro hz
    obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hz
    exact ⟨g • x, MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩,rfl⟩

variable {D b Γ hΓ}
theorem AfterResolution.flags {obs : ρ.An s → Set (D.Domain b)}
    (hl : AfterResolution D b Γ hΓ obs) :
    letI := D.flagAction b Γ hΓ
    Prescribed.Lifts Γ (fun y ↦ Subtype.val '' obs y) := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  intro y
  obtain ⟨n,c,hy,B,hB⟩ := hl y
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp hB
  let T := c.source ∩ c ⁻¹' U
  have ht : IsOpen T := c.continuousOn.isOpen_inter_preimage c.open_source ho
  refine ⟨T,ht,⟨hy,hm⟩,fun z ↦ (B (c z)).val,?_,?_⟩
  · intro z hz
    refine ⟨n,c,hz.1,?_⟩
    have h := (horizontal_iff_griffiths (F := fun w ↦ (B w).val)
      (hu hz.2).1.subtype_val).mpr (hu hz.2).2.1
    apply h.congr
    filter_upwards [c.open_target.eventually_mem (c.map_source hz.1)] with w hw
    rw [c.right_inv hw]
  · intro z hz
    have he := (hu hz.2).2.2
    rw [c.left_inv hz.1] at he
    change MulAction.orbit Γ (B (c z)).val = Subtype.val '' obs z
    rw [← he, forget_orbit D b Γ hΓ]

variable {A : Atlas (Sp ℂ)} {J : ComplexAtlas A} {I : Scheme.{0}}
    {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {m : ℕ} {e : J.reduced.obj.ratPt → Cn m} {period : J.obj.ratPt → Set (D.Domain b)}

/-- The orbit equation is on the entire domain of **each** chart of the
reduction, with the original (possibly nonreduced) atlas as the source of
`period`. It also determines the values of the selected subfamily. -/
def Projects (period : J.obj.ratPt → Set (D.Domain b)) (L : D.Lifts b Γ hΓ J.reduced) : Prop :=
  letI := D.domainAction b Γ hΓ
  ∀ i x, MulAction.orbit Γ (L.val i x) = period (J.objPoints x.val)

/-- From lifts after resolution to the actual Definition 1.2 interface.
The only loop condition concerns exceptional fibres. Finiteness and arrow
invariance are imposed on the original period, before reduction. -/
theorem localCharts [Countable Γ]
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ r, period (J.source r) = period (J.target r))
    (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
    (hl : AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (he : Ambient e (locus i J.reduced.obj.π (Sp.pt (.id ℂ))))
    (hn : ScalarRemovable e (locus i J.reduced.obj.π (Sp.pt (.id ℂ))))
    (hz : ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)), VanishingLoops (p.an hp.over ⁻¹' {x})) :
    ∃ L : D.Lifts.{0} b Γ hΓ J.reduced, Projects (J := J) period L := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let q (x : J.reduced.obj.ratPt) := Subtype.val '' period (J.objPoints x)
  have fin (d : Set (Flag (D.model b))) : (q ⁻¹' {d}).Finite := by
    apply ((hf (Subtype.val ⁻¹' d)).preimage J.objPoints.injective.injOn).subset
    intro x hx
    change period (J.objPoints x) = Subtype.val ⁻¹' d
    change Subtype.val '' period (J.objPoints x) = d at hx
    rw [← hx, Set.preimage_image_eq _ Subtype.val_injective]
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  choose U ho hx B proj hol hor disc using
    (Prescribed.descent (period := q) hm hp hd he hn hz fin hl.flags)
  have pure (i) (x : U i) : D.Pure b (B i x.val).fil := by
    have mem : B i x.val ∈ q x.val := by
      rw [← proj i x.val x.property]
      exact MulAction.mem_orbit_self _
    obtain ⟨F,_,eq⟩ := mem
    rw [← eq]
    exact F.property
  let v (i) (x : U i) : D.Domain b := ⟨B i x.val,pure i x⟩
  have eq (i) (x : U i) : MulAction.orbit Γ (v i x) = period (J.objPoints x.val) := by
    apply Subtype.val_injective.image_injective
    rw [forget_orbit D b Γ hΓ]
    exact proj i _ x.property
  refine ⟨{ Index := J.reduced.obj.ratPt, dom := U, isOpen := ho, cover := fun x ↦ ⟨x,hx x⟩,
            val := v, hol := ?_, discrete := ?_, transverse := ?_, orbits := ?_ },eq⟩
  · exact fun i x ↦ regAt_subtype.mpr ((hol i _ x.property).comp regAt_subtype_val)
  · intro i
    apply (discrete_fibres_iff_isolated _).mpr
    intro x
    obtain ⟨O,hopen,heq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      (disc i (B i x.val)).2 x.val ⟨x.property,rfl⟩
    have hxO : x.val ∈ O := (show x.val ∈ O ∩ (U i ∩ B i ⁻¹' {B i x.val}) by rw [heq]; exact rfl).1
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hopen.eventually_mem hxO)] with y hy hxy
    apply Subtype.ext
    exact show y.val ∈ ({x.val} : Set J.reduced.obj.ratPt) from heq ▸
      (show y.val ∈ O ∩ (U i ∩ B i ⁻¹' {B i x.val}) from ⟨hy,y.property,congrArg Subtype.val hxy⟩)
  · intro i Z _ a j y hy hs
    obtain ⟨c,hc⟩ := hs.hasDim_an (x := y)
    have hφ : HolAt (j ∘ c.symm) (c y) := (a.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc))
    have hu : (j ∘ c.symm) (c y) ∈ U i := by rw [Function.comp_apply, c.left_inv hc]; exact hy
    have hhor := (horizontal_iff_griffiths ((hol i _ hu).comp hφ)).mp (hor i _ _ hφ hu)
    refine ⟨_,c,hc,?_⟩
    intro u k t ht hm'
    change fderiv ℂ t (c y) u ∈ (B i (j y)).fil (k-1)
    have hd' := hhor u k t ht (hm'.mono fun _ hw ↦ hw.choose_spec)
    simpa only [Function.comp_apply,c.left_inv hc] using hd'
  · intro i j r hi hj
    rw [eq,eq,J.objPoints_source,J.objPoints_target]
    exact ha (J.arrPoints r)
end Pure

#print axioms Pure.localCharts

#print axioms Prescribed.descent
#print axioms Pure.AfterResolution.flags

#print axioms Prescribed.section_normalized
#print axioms Prescribed.continue_fibre
#print axioms tests_of_removable
#print axioms comparison_of_removable
#print axioms input_of_normal
end Positive.TheoremSix
end
