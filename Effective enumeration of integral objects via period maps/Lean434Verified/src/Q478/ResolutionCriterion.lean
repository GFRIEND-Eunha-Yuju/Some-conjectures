import Q478.ResolutionDescent

/-!
# Local lifting on a possibly singular embedded atlas (§6)

Use ambient holomorphic germs to express holomorphicity on the reduced atlas.
The scalar extension property is intrinsic to the embedded base and its regular
open. It mentions neither the resolution nor a period domain. Smooth tests can
have image in the exceptional locus if they lift generically to the resolution.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Q478.Res

variable {X A E Y F D : Type*} [TopologicalSpace X] [NormedAddCommGroup A]
  [NormedSpace ℂ A] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace D] [ChartedSpace F D]
  {e : X → A} {R U : Set X} {π : Y → X} {g : X → D}

/-- A holomorphic germ on an embedded, possibly singular, space. -/
def AmbientGerm (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F D]
    (e : X → A) (g : X → D) (x : X) : Prop :=
  ∃ f : A → D, ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, F) ω f (e x) ∧ g =ᶠ[𝓝 x] f ∘ e

/-- The scalar Riemann extension condition for the regular open `R`. Values of
`u` outside `R` are arbitrary. Only a bound near the specified point is used. -/
def ScalarRemovable (e : X → A) (R : Set X) : Prop :=
  ∀ (x : X) (u : X → ℂ) (C : ℝ),
    (∀ᶠ z in 𝓝 x, z ∈ R → ‖u z‖ ≤ C ∧ AmbientGerm ℂ e u z) →
    ∃ f : A → ℂ, ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ) ω f (e x) ∧
      ∀ᶠ z in 𝓝 x, z ∈ R → u z = f (e z)

/-- The inverse on the regular open extends locally as a map from the ambient
space. No extension of this inverse at singular points is required. -/
def RegularInverse (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    (e : X → A) (π : Y → X) (R : Set X) : Prop :=
  ∀ x ∈ R, ∃ s : A → Y, ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω s (e x) ∧
    π ∘ s ∘ e =ᶠ[𝓝 x] id

/-- Assemble scalar extensions in a single chart. Finiteness of the dimension
is used to intersect the coordinate neighbourhoods. -/
theorem ScalarRemovable.map_germ [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ω D]
    (hn : ScalarRemovable e R) (he : Continuous e) (hr : Dense R)
    (hU : IsOpen U) (hc : ContinuousOn g U) (hg : ∀ z ∈ U, z ∈ R → AmbientGerm F e g z)
    {x : X} (hx : x ∈ U) : AmbientGerm F e g x := by
  let d := chartAt F (g x)
  have hd : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω d d.source := contMDiffOn_chart
  have hd' : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω d.symm d.target := contMDiffOn_chart_symm
  have hx' : g x ∈ d.source := mem_chart_source F (g x)
  let V := U ∩ g ⁻¹' d.source
  have hV : IsOpen V := hc.isOpen_inter_preimage hU d.open_source
  have hxV : x ∈ V := ⟨hx, hx'⟩
  let B := (Module.finBasis ℂ F).equivFunL
  let u := B ∘ d ∘ g
  have hu : ContinuousOn u V := B.continuous.comp_continuousOn
    (d.continuousOn.comp (hc.mono inter_subset_left) (fun _ hz ↦ hz.2))
  have coord (k : Fin (Module.finrank ℂ F)) : ∃ f : A → ℂ,
      ContDiffAt ℂ ω f (e x) ∧ ∀ᶠ z in 𝓝 x, u z k = f (e z) := by
    let L : F →L[ℂ] ℂ := (ContinuousLinearMap.proj k).comp B.toContinuousLinearMap
    let v := fun z ↦ u z k
    have hv : ContinuousOn v V := (continuous_apply k).comp_continuousOn hu
    have hb := (hv.continuousAt (hV.mem_nhds hxV)).norm.eventually
      (gt_mem_nhds (lt_add_one ‖v x‖))
    obtain ⟨f, hf, heq⟩ := hn x v (‖v x‖ + 1) (by
      filter_upwards [hb, hV.mem_nhds hxV] with z hz hzV hzR
      obtain ⟨r, hreg, her⟩ := hg z hzV.1 hzR
      have hz' : r (e z) ∈ d.source := (show g z = r (e z) from her.self_of_nhds) ▸
        (show g z ∈ d.source from hzV.2)
      refine ⟨le_of_lt hz, L ∘ d ∘ r, L.contMDiff.contMDiffAt.comp _
        ((hd.contMDiffAt (d.open_source.mem_nhds hz')).comp _ hreg), ?_⟩
      exact her.fun_comp (L ∘ d))
    refine ⟨f, contMDiffAt_iff_contDiffAt.mp hf, ?_⟩
    have hnear := heq.eventually_nhds
    have hcf := ((contMDiffAt_iff_contDiffAt.mp hf).analyticAt.eventually_analyticAt)
    filter_upwards [hnear, hV.mem_nhds hxV, he.continuousAt.eventually hcf] with z hz hzV hfz
    exact tendsto_nhds_unique_of_frequently_eq (hv.continuousAt (hV.mem_nhds hzV))
      (hfz.continuousAt.comp he.continuousAt) ((mem_closure_iff_frequently.mp (hr z)).mp hz)
  choose f hf hfe using coord
  let r := fun a ↦ B.symm (fun k ↦ f k a)
  have hr' : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, F) ω r (e x) := by
    apply contMDiffAt_iff_contDiffAt.mpr
    exact B.symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr hf)
  have eq : ∀ᶠ z in 𝓝 x, d (g z) = r (e z) := by
    filter_upwards [eventually_all.mpr hfe] with z hz
    exact B.injective ((funext hz).trans (B.apply_symm_apply _).symm)
  have ht : r (e x) ∈ d.target := eq.self_of_nhds ▸ d.map_source hx'
  refine ⟨d.symm ∘ r, (hd'.contMDiffAt (d.open_target.mem_nhds ht)).comp _ hr', ?_⟩
  filter_upwards [eq, hV.mem_nhds hxV] with z hz hzV
  exact (d.left_inv (show g z ∈ d.source from hzV.2)).symm.trans (congrArg d.symm hz)

/-- Even the extension property for bounded locally constant scalars suffices
for connectedness. A separation of a compact fibre gives the two values 0 and 1
on a saturated neighbourhood. The dense inverse graph recovers both limits. -/
theorem ScalarRemovable.connected [T2Space Y] (hn : ScalarRemovable e R)
    (he : Continuous e) (hr : Dense R) (ho : IsOpen R) (hπ : IsProperMap π)
    (hs : RegularInverse E e π R) (hi : InjOn π (π ⁻¹' R)) (hd : Dense (π ⁻¹' R))
    (x : X) : IsConnected (π ⁻¹' {x}) := by
  classical
  have surj : Function.Surjective π := by
    intro t
    exact closure_minimal (show R ⊆ range π by
      intro z hz
      obtain ⟨s, _, h⟩ := hs z hz
      exact ⟨s (e z), h.self_of_nhds⟩) hπ.isClosedMap.isClosed_range (hr t)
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
    have es : s =ᶠ[𝓝 z] r ∘ e := by
      have rseq : ∀ᶠ w in 𝓝 z, π (r (e w)) = w := er
      filter_upwards [rseq, ho.mem_nhds hzR] with w h hw'
      exact hi (show π (s w) ∈ R by rwa [hsec]) (show π (r (e w)) ∈ R by rwa [h]) ((hsec _).trans h.symm)
    have cs : ContinuousAt s z := (hreg.continuousAt.comp he.continuousAt).congr es.symm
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

section Tests

variable {B T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace T] [ChartedSpace B T] {V : Set T} {t : T → X}
  {H : Set (TangentBundle 𝓘(ℂ, F) D)}

/-- A smooth test need only factor through the resolution locally on a dense
subset. In particular it need not admit a global lift. -/
def FactorsGenerically (B E : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace B T] [ChartedSpace E Y]
    (π : Y → X) (t : T → X) (V : Set T) : Prop :=
  V ⊆ closure {z ∈ V | ∃ s : T → Y, MDifferentiableAt 𝓘(ℂ, B) 𝓘(ℂ, E) s z ∧
    π ∘ s =ᶠ[𝓝 z] t}

theorem RegularInverse.factors (hs : RegularInverse E e π R) (hV : IsOpen V)
    (ht : ContinuousOn t V) (ha : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, A) ω (e ∘ t) V)
    (hd : V ⊆ closure (V ∩ t ⁻¹' R)) : FactorsGenerically B E π t V := by
  refine hd.trans (closure_mono ?_)
  rintro z ⟨hz, hr⟩
  obtain ⟨s, hs', heq⟩ := hs _ hr
  exact ⟨hz, s ∘ e ∘ t, (hs'.comp z (ha.contMDiffAt (hV.mem_nhds hz))).mdifferentiableAt
    (by simp), (ht.continuousAt (hV.mem_nhds hz)).eventually heq⟩

private theorem tangent_eq {f k : T → D} (v : TangentBundle 𝓘(ℂ, B) T)
    (hn : f =ᶠ[𝓝 v.proj] k) : tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) f v = tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) k v := by
  have h := tangentMapWithin_congr (I := 𝓘(ℂ, B)) (I' := 𝓘(ℂ, F)) (f := f) (f₁ := k)
    (s := {z | f z = k z}) (fun _ hz ↦ hz) v hn.self_of_nhds
  have hs : {z | f z = k z} ∈ 𝓝 v.proj := hn
  unfold tangentMapWithin at h
  rw [mfderivWithin_of_mem_nhds hs, mfderivWithin_of_mem_nhds hs] at h
  exact h

/-- The chain rule on the dense factorization locus and closedness in the
whole tangent bundle give Griffiths transversality, including at critical points. -/
theorem FactorsGenerically.horizontal [IsManifold 𝓘(ℂ, B) 1 T] [IsManifold 𝓘(ℂ, F) 1 D]
    (hs : FactorsGenerically B E π t V) (hV : IsOpen V) (ht : ContinuousOn t V)
    (ha : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, A) ω (e ∘ t) V) (hm : MapsTo t V U)
    (hg : ∀ x ∈ U, AmbientGerm F e g x) (hH : IsClosed H)
    (up : ∀ y, π y ∈ U → MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) (g ∘ π) y)
    (hor : ∀ v : TangentBundle 𝓘(ℂ, E) Y, π v.proj ∈ U → tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (g ∘ π) v ∈ H) :
    ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, F) ω (g ∘ t) V ∧
      ∀ v : TangentBundle 𝓘(ℂ, B) T, v.proj ∈ V → tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) (g ∘ t) v ∈ H := by
  have an : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, F) ω (g ∘ t) V := by
    intro z hz
    obtain ⟨f, hf, heq⟩ := hg _ (hm hz)
    exact ((hf.comp z (ha.contMDiffAt (hV.mem_nhds hz))).congr_of_eventuallyEq
      ((ht.continuousAt (hV.mem_nhds hz)).eventually heq)).contMDiffWithinAt
  let S := {z ∈ V | ∃ s : T → Y, MDifferentiableAt 𝓘(ℂ, B) 𝓘(ℂ, E) s z ∧ π ∘ s =ᶠ[𝓝 z] t}
  have onS : ∀ v : TangentBundle 𝓘(ℂ, B) T, v.proj ∈ S → tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) (g ∘ t) v ∈ H := by
    rintro v ⟨hv, s, hd, he⟩
    have hu : π (s v.proj) ∈ U := (show π (s v.proj) = t v.proj from he.self_of_nhds).symm ▸ hm hv
    have eq : g ∘ t =ᶠ[𝓝 v.proj] (g ∘ π) ∘ s := he.symm.fun_comp g
    rw [tangent_eq v eq, tangentMap_comp_at v (up _ hu) hd]
    exact hor _ hu
  let pr : TangentBundle 𝓘(ℂ, B) T → T := fun v ↦ v.proj
  have hop : IsOpenMap pr := FiberBundle.isOpenMap_proj B (TangentSpace 𝓘(ℂ, B) (M := T))
  have hc : ContinuousOn (tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) (g ∘ t)) (pr ⁻¹' V) := by
    apply (an.continuousOn_tangentMapWithin (by simp) hV.uniqueMDiffOn).congr
    intro v hv
    unfold tangentMapWithin tangentMap
    rw [mfderivWithin_of_mem_nhds (hV.mem_nhds (show v.proj ∈ V from hv))]
  refine ⟨an, fun v hv ↦ ?_⟩
  have hvS : v ∈ closure (pr ⁻¹' S) := hop.preimage_closure_subset_closure_preimage (hs hv)
  have hpr : Continuous pr := FiberBundle.continuous_proj B (TangentSpace 𝓘(ℂ, B) (M := T))
  exact hH.mem_of_frequently_of_tendsto ((mem_closure_iff_frequently.mp hvS).mono onS)
    (hc.continuousAt ((hV.preimage hpr).mem_nhds hv))

end Tests

variable {G I P : Type*} {q : D → P} {period : X → P}
  {H : Set (TangentBundle 𝓘(ℂ, F) D)}

/-- The alternative in the second clause is the topological input of the klt
argument. Both clauses involve just the resolution and the marked point. -/
def ResolutionTopology (p : C(Y, X)) (y : Y) : Prop :=
  FibreAssembly (p ⁻¹' {p y}) ∨
    (Function.Injective (FundamentalGroup.map p y) ∧
      ∃ U : Set X, IsOpen U ∧ p y ∈ U ∧ SimplyConnectedSpace U)

/-- A chart on the original atlas. The two pullback fields allow tests wholly
inside the singular locus. The chart itself is given by ambient analytic germs. -/
structure PeriodChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F D]
    (e : X → A) (π : Y → X) (period : X → P) (q : D → P)
    (H : Set (TangentBundle 𝓘(ℂ, F) D)) (U : Set X) (g : X → D) : Prop where
  isOpen : IsOpen U
  analytic : ∀ x ∈ U, AmbientGerm F e g x
  projects : ∀ x ∈ U, q (g x) = period x
  finite : ∀ d, (U ∩ g ⁻¹' {d}).Finite
  pullback : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (g ∘ π) (π ⁻¹' U)
  horizontal : ∀ v : TangentBundle 𝓘(ℂ, E) Y, π v.proj ∈ U →
    tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (g ∘ π) v ∈ H

/-- Transversality on every smooth chart meeting the regular open densely,
or more generally every test which factors generically through the resolution. -/
theorem PeriodChart.test {B T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace T] [ChartedSpace B T] [IsManifold 𝓘(ℂ, B) 1 T] [IsManifold 𝓘(ℂ, F) 1 D]
    (c : PeriodChart E F e π period q H U g) (hπ : Continuous π) (hH : IsClosed H)
    (hs : RegularInverse E e π R) {V : Set T} (hV : IsOpen V) {t : T → X}
    (ht : ContinuousOn t V) (ha : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, A) ω (e ∘ t) V) (hm : MapsTo t V U)
    (hd : V ⊆ closure (V ∩ t ⁻¹' R) ∨ FactorsGenerically B E π t V) :
    ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, F) ω (g ∘ t) V ∧
      ∀ v : TangentBundle 𝓘(ℂ, B) T, v.proj ∈ V → tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) (g ∘ t) v ∈ H := by
  have fac := hd.elim (hs.factors hV ht ha) id
  exact fac.horizontal hV ht ha hm c.analytic hH (fun y hy ↦
    (c.pullback.contMDiffAt ((c.isOpen.preimage hπ).mem_nhds hy)).mdifferentiableAt (by simp)) c.horizontal

open LiftGerm

variable [T2Space Y] [BaireSpace Y] [T35Space D] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, F) ω D] [Countable G] [Group G] [MulAction G D]

/-- Prescribe a germ on the resolution. The descended chart exists near the
corresponding point of the original, possibly singular, finite-fibre atlas. -/
theorem ScalarRemovable.period_chart
    (hn : ScalarRemovable e R) (he : Continuous e) (hr : Dense R)
    (hs : RegularInverse E e π R) (hπ : IsProperMap π) (hc : ∀ x, IsConnected (π ⁻¹' {x}))
    (hfin : ∀ p, (period ⁻¹' {p}).Finite)
    (orbit : ∀ d d', q d = q d' ↔ ∃ a : G, d = a • d')
    (ha : ∀ a : G, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (fun d : D ↦ a • d))
    (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(ℂ, F) 𝓘(ℂ, F) (fun d : D ↦ a • d)) H H)
    (W : I → Set Y) (f : I → Y → D) (ho : ∀ i, IsOpen (W i)) (cover : ∀ y, ∃ i, y ∈ W i)
    (hf : ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (f i) (W i))
    (hq : ∀ i y, y ∈ W i → q (f i y) = period (π y))
    (hhor : ∀ i (v : TangentBundle 𝓘(ℂ, E) Y), v.proj ∈ W i → tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (f i) v ∈ H)
    (y₀ : Y) (ht : ResolutionTopology ⟨π, hπ.continuous⟩ y₀) (i : I) (hi : y₀ ∈ W i) :
    ∃ V : Set X, π y₀ ∈ V ∧ ∃ g : X → D, PeriodChart E F e π period q H V g ∧
      g ∘ π =ᶠ[𝓝 y₀] f i ∧ ∀ y ∈ π ⁻¹' V, ∃ j, ∃ a : G, y ∈ W j ∧ g ∘ π =ᶠ[𝓝 y] (fun z ↦ a • f j z) := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  let b := fun j (a : G) (y : Y) ↦ a • f j y
  have hb : ∀ j c, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (b j c) (W j) := fun j c ↦
    (ha c).comp_contMDiffOn (hf j)
  have orb : ∀ j y, y ∈ W j → ∀ d, q d = period (π y) ↔ ∃ c, d = b j c y := by
    intro j y hj d
    rw [← hq j y hj]
    exact orbit _ _
  have cont : ∃ V : Set X, IsOpen V ∧ π y₀ ∈ V ∧ ∃ L : Y → D, L =ᶠ[𝓝 y₀] b i 1 ∧
      ∀ y ∈ π ⁻¹' V, ∃ j c, y ∈ W j ∧ L =ᶠ[𝓝 y] b j c := by
    rcases ht with hk | ⟨hiπ, V, hV, hx, hsc⟩
    · obtain ⟨V, hV, hx, _, rest⟩ := continue_near_fibre hπ (y₀ := y₀) hk univ_mem ho cover hb
        (fun j k c y hj hk' ↦ (orb k y hk' _).mp ((orb j y hj _).mpr ⟨c, rfl⟩)) i 1 hi
      exact ⟨V, hV, hx, rest⟩
    · have conn := connected_resolution_preimage π V hπ.isClosedMap
        (isConnected_iff_connectedSpace.mpr (inferInstance : ConnectedSpace V)) (fun t _ ↦ hc t)
      obtain ⟨L, _, _, hL, hloc⟩ := analytic_continuation ⟨π, hπ.continuous⟩ V hV conn period q
        ho cover hb orb ⟨y₀, hx⟩ hiπ i 1 hi
      exact ⟨V, hV, hx, L, hL, hloc⟩
  obtain ⟨V, hV, hx, L, hL₀, hloc⟩ := cont
  have hL : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω L (π ⁻¹' V) := by
    intro y hy
    obtain ⟨j, c, hj, heq⟩ := hloc y hy
    exact (((hb j c).contMDiffAt ((ho j).mem_nhds hj)).congr_of_eventuallyEq heq).contMDiffWithinAt
  let r : C(↥(π ⁻¹' V), V) := ⟨V.restrictPreimage π, hπ.continuous.restrictPreimage⟩
  have hrV : ∀ t, IsConnected (r ⁻¹' {t}) :=
    connected_restrict_fibre ⟨π, hπ.continuous⟩ hV (fun t _ ↦ hc t)
  have quotient : IsQuotientMap r := (hπ.isClosedMap.restrictPreimage V).isQuotientMap r.continuous
    (fun t ↦ (hrV t).nonempty)
  let l : C(↥(π ⁻¹' V), D) := ⟨_, hL.continuousOn.domRestrict⟩
  have hlq (z) : q (l z) = period (r z).val := by
    obtain ⟨j, c, hj, he⟩ := hloc z.val z.property
    exact (orb j z.val hj _).mpr ⟨c, he.self_of_nhds⟩
  have factor : Function.FactorsThrough l r := by
    refine factor_through_orbits r l q (fun t ↦ period t.val) hrV hlq (fun z ↦ ?_)
    obtain ⟨j, hj⟩ := cover z.val
    apply (countable_range (fun c ↦ b j c z.val)).mono
    intro d hd
    obtain ⟨c, he⟩ := (orb j z.val hj d).mp ((show q d = q (l z) from hd).trans (hlq z))
    exact ⟨c, he.symm⟩
  let lift := quotient.lift l factor
  let g := Function.extend Subtype.val lift (fun _ ↦ L y₀)
  have hext (t : V) : g t.val = lift t := Subtype.val_injective.extend_apply lift _ t
  have hcont : ContinuousOn g V := continuousOn_iff_continuous_domRestrict.mpr
    (lift.continuous.congr (fun t ↦ (hext t).symm))
  have eq : EqOn (g ∘ π) L (π ⁻¹' V) := by
    intro y hy
    let z : ↥(π ⁻¹' V) := ⟨y, hy⟩
    exact (hext (r z)).trans (DFunLike.congr_fun (quotient.lift_comp l factor) z)
  have germ (y : Y) (hy : y ∈ π ⁻¹' V) : g ∘ π =ᶠ[𝓝 y] L :=
    ((hV.preimage hπ.continuous).eventually_mem hy).mono fun _ h ↦ eq h
  have hbase (t : X) (ht : t ∈ V) : q (g t) = period t := by
    obtain ⟨y, hy⟩ := (hc t).nonempty
    change π y = t at hy
    subst t
    exact (congrArg q (eq (show y ∈ π ⁻¹' V from ht))).trans (hlq ⟨y, ht⟩)
  have above := hL.congr eq
  have an : ∀ x ∈ V, AmbientGerm F e g x := by
    refine fun x h ↦ hn.map_germ he hr hV hcont ?_ h
    intro z hz hzr
    obtain ⟨s, hs', er⟩ := hs z hzr
    have hz' : π (s (e z)) ∈ V := (show π (s (e z)) = z from er.self_of_nhds).symm ▸ hz
    exact ⟨(g ∘ π) ∘ s, (above.contMDiffAt ((hV.preimage hπ.continuous).mem_nhds hz')).comp _ hs',
      er.symm.fun_comp g⟩
  have hor (v : TangentBundle 𝓘(ℂ, E) Y) (hv : π v.proj ∈ V) :
      tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (g ∘ π) v ∈ H := by
    obtain ⟨j, c, hj, heq⟩ := hloc v.proj hv
    have df := ((hf j).contMDiffAt ((ho j).mem_nhds hj)).mdifferentiableAt (by simp)
    rw [tangent_eq v ((germ _ hv).trans heq)]
    change tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) ((fun d : D ↦ c • d) ∘ f j) v ∈ H
    rw [tangentMap_comp_at v ((ha c _).mdifferentiableAt (by simp)) df]
    exact hinv c (hhor j v hj)
  refine ⟨V, hx, g, ⟨hV, an, hbase, ?_, above, hor⟩, ?_, ?_⟩
  · exact finite_lift_fibres_on id V period q g (fun _ _ _ _ h ↦ h) hfin hbase
  · exact ((germ _ hx).trans hL₀).mono fun z hz ↦ hz.trans (one_smul G (f i z))
  · intro y hy
    obtain ⟨j, a, hj, heq⟩ := hloc y hy
    exact ⟨j, a, hj, (germ _ hy).trans heq⟩

/-- Local lifting criterion for a finite-fibre period on a reduced embedded
atlas. Only the original map has a finiteness hypothesis. The pointwise choice
of topology allows different singularity types on the same atlas. The last
clause tests any two charts at the ends of an arrow. -/
theorem local_lifting_criterion {Arrow : Type*} (src dst : Arrow → X)
    (hn : ScalarRemovable e R) (he : Continuous e) (hr : Dense R) (hR : IsOpen R)
    (hs : RegularInverse E e π R) (hπ : IsProperMap π)
    (hi : InjOn π (π ⁻¹' R)) (hd : Dense (π ⁻¹' R))
    (ht : ∀ y, ResolutionTopology ⟨π, hπ.continuous⟩ y)
    (hfin : ∀ p, (period ⁻¹' {p}).Finite) (harrow : ∀ a, period (src a) = period (dst a))
    (orbit : ∀ d d', q d = q d' ↔ ∃ a : G, d = a • d')
    (ha : ∀ a : G, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (fun d : D ↦ a • d))
    (hH : IsClosed H) (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(ℂ, F) 𝓘(ℂ, F) (fun d : D ↦ a • d)) H H)
    (W : I → Set Y) (f : I → Y → D) (ho : ∀ i, IsOpen (W i)) (cover : ∀ y, ∃ i, y ∈ W i)
    (hf : ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (f i) (W i))
    (hq : ∀ i y, y ∈ W i → q (f i y) = period (π y))
    (hhor : ∀ i (v : TangentBundle 𝓘(ℂ, E) Y), v.proj ∈ W i → tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (f i) v ∈ H) :
    ∃ (V : X → Set X) (g : X → X → D),
      (∀ x, x ∈ V x ∧ PeriodChart E F e π period q H (V x) (g x)) ∧
      (∀ (B T : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace T]
        [ChartedSpace B T] [IsManifold 𝓘(ℂ, B) 1 T] (x : X) (O : Set T) (t : T → X),
        IsOpen O → ContinuousOn t O → ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, A) ω (e ∘ t) O →
        MapsTo t O (V x) → (O ⊆ closure (O ∩ t ⁻¹' R) ∨ FactorsGenerically B E π t O) →
        ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, F) ω (g x ∘ t) O ∧ ∀ v : TangentBundle 𝓘(ℂ, B) T,
          v.proj ∈ O → tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) (g x ∘ t) v ∈ H) ∧
      ∀ a x z, src a ∈ V x → dst a ∈ V z → ∃ c : G, g x (src a) = c • g z (dst a) := by
  have hc := hn.connected he hr hR hπ hs hi hd
  have charts : ∀ x, ∃ (V : Set X) (g : X → D), x ∈ V ∧ PeriodChart E F e π period q H V g := by
    intro x
    obtain ⟨y, hy⟩ := (hc x).nonempty
    change π y = x at hy
    subst x
    obtain ⟨i, hyi⟩ := cover y
    obtain ⟨V, hv, g, cg, _⟩ := hn.period_chart he hr hs hπ hc hfin orbit ha hinv W f ho cover
      hf hq hhor y (ht y) i hyi
    exact ⟨V, g, hv, cg⟩
  choose V g hg using charts
  refine ⟨V, g, hg, ?_, ?_⟩
  · intro B T _ _ _ _ _ x O t hO hct hat hm hgen
    exact (hg x).2.test hπ.continuous hH hs hO hct hat hm hgen
  · intro a x z hx hz
    exact (orbit _ _).mp (((hg x).2.projects _ hx).trans
      ((harrow a).trans ((hg z).2.projects _ hz).symm))

/-- On an ambient open model the scalar condition follows from the transverse
disc theorem. The possible exceptional set can be smaller than a hypersurface. -/
theorem scalarRemovable_of_hypersurface {S : Set A}
    (h : ∀ x : A, ∃ p : A → ℂ, AnalyticAt ℂ p x ∧ (∃ᶠ y in 𝓝 x, p y ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, p y ≠ 0 → y ∈ S) : ScalarRemovable id S := by
  intro x u C hu
  obtain ⟨p, hp, hn, hs⟩ := h x
  have an (z : A) (hz : AmbientGerm ℂ id u z) : AnalyticAt ℂ u z := by
    obtain ⟨f, hf, heq⟩ := hz
    exact (contMDiffAt_iff_contDiffAt.mp hf).analyticAt.congr heq.symm
  obtain ⟨f, hf, heq⟩ := exists_analyticAt_of_bounded_off_zero (f := u) (C := C)
    (by filter_upwards [hu, hs] with z hz hzs hne; exact (hz (hzs hne)).1) hp hn
    (by filter_upwards [hu, hs] with z hz hzs hne; exact an z (hz (hzs hne)).2)
  exact ⟨f, contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt,
    hu.mono fun z hz hzs ↦ (heq z (an z (hz hzs).2).continuousAt).symm⟩

/- Discreteness is on the atlas before taking the pullback to the resolution. -/
omit [T2Space Y] [BaireSpace Y] [T35Space D] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, F) ω D] in
theorem PeriodChart.discrete [T1Space X] (c : PeriodChart E F e π period q H U g) (d : D) :
    IsDiscrete (U ∩ g ⁻¹' {d}) := (c.finite d).isDiscrete

/- For an open smooth parametrization of the atlas, density follows from
openness. This gives the smooth-locus condition of Definition 1.2 directly. -/
omit [T2Space Y] [BaireSpace Y] [T35Space D] [FiniteDimensional ℂ F] in
theorem PeriodChart.smooth_open {B T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace T] [ChartedSpace B T] [IsManifold 𝓘(ℂ, B) 1 T]
    (c : PeriodChart E F e π period q H U g) (hπ : Continuous π) (hH : IsClosed H)
    (hs : RegularInverse E e π R) (hr : Dense R) {V : Set T} (hV : IsOpen V) {t : T → X}
    (ht : ContinuousOn t V) (ho : ∀ W ⊆ V, IsOpen W → IsOpen (t '' W))
    (ha : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, A) ω (e ∘ t) V) (hm : MapsTo t V U) :
    ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, F) ω (g ∘ t) V ∧
      ∀ v : TangentBundle 𝓘(ℂ, B) T, v.proj ∈ V → tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) (g ∘ t) v ∈ H := by
  refine c.test hπ hH hs hV ht ha hm (.inl ?_)
  intro z hz
  apply mem_closure_iff.mpr
  intro W hW hw
  obtain ⟨_, ⟨a, ha', rfl⟩, har⟩ := mem_closure_iff.mp (hr (t z)) (t '' (W ∩ V))
    (ho _ inter_subset_right (hW.inter hV)) ⟨z, ⟨hw, hz⟩, rfl⟩
  exact ⟨a, ha'.1, ha'.2, har⟩

end Q478.Res
