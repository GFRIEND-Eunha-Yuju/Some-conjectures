import Q478.ResolutionCriterion

/-!
# A local-to-global form of the resolution criterion (§6, Definition 1.2)

The local comparison of fundamental groups uses nested neighbourhoods. For
an isolated point with simply connected smooth punctured neighbourhood we
continue on the regular inverse image, then across the exceptional fibre.
The latter argument uses nonseparation by a complex analytic zero set.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Q478.Res

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Local form of the comparison used at a klt point. A single base point
suffices. Loops in `U` need only contract in `N`. -/
def LocalComparison (p : C(Y, X)) (U : Set X) : Prop :=
  ∃ (N : Set X) (_ : IsOpen N) (h : U ⊆ N) (z : ↥(p ⁻¹' U)),
    Function.Injective (FundamentalGroup.map
      (⟨N.restrictPreimage p, p.continuous.restrictPreimage⟩ : C(↥(p ⁻¹' N), N))
      (Set.inclusion (preimage_mono h) z)) ∧
    ∀ γ : FundamentalGroup U ⟨p z, z.property⟩,
      FundamentalGroup.map (ContinuousMap.inclusion h) _ γ = 1

/-- The usual simply connected small neighbourhood is sufficient. -/
theorem LocalComparison.of_simplyConnected (p : C(Y, X)) {U N : Set X}
    [SimplyConnectedSpace U] (hn : IsOpen N) (h : U ⊆ N) (z : ↥(p ⁻¹' U))
    (hi : Function.Injective (FundamentalGroup.map
      (⟨N.restrictPreimage p, p.continuous.restrictPreimage⟩ : C(↥(p ⁻¹' N), N))
      (Set.inclusion (preimage_mono h) z))) : LocalComparison p U := by
  refine ⟨N, hn, h, z, hi, fun γ ↦ ?_⟩
  rw [Subsingleton.elim γ 1, map_one]

private theorem map_loop_comp {Z : Type*} [TopologicalSpace Z] (g : C(Y, X)) (f : C(Z, Y))
    (z : Z) (γ : FundamentalGroup Z z) : FundamentalGroup.map (g.comp f) z γ =
      FundamentalGroup.map g (f z) (FundamentalGroup.map f z γ) :=
  congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.map_comp (p := γ.toPath) (f := f) (g := g))

/-- A trivial image of the local fundamental group in the resolution is enough
for continuation. This conclusion concerns all coverings at once. -/
def VanishingLoops (S : Set Y) : Prop :=
  ∃ z : S, ∀ γ : FundamentalGroup S z,
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y)) z γ = 1

theorem LocalComparison.vanishing {p : C(Y, X)} {U : Set X} (h : LocalComparison p U) :
    VanishingLoops (p ⁻¹' U) := by
  obtain ⟨N, _, hu, z, hi, hz⟩ := h
  let i := ContinuousMap.inclusion (preimage_mono hu : p ⁻¹' U ⊆ p ⁻¹' N)
  let j := ContinuousMap.inclusion hu
  let k : C(↥(p ⁻¹' N), Y) := ⟨_, continuous_subtype_val⟩
  let r : C(↥(p ⁻¹' U), U) := ⟨U.restrictPreimage p, p.continuous.restrictPreimage⟩
  let s : C(↥(p ⁻¹' N), N) := ⟨N.restrictPreimage p, p.continuous.restrictPreimage⟩
  refine ⟨z, fun γ ↦ (map_loop_comp k i z γ).trans ?_⟩
  have hzero : FundamentalGroup.map i z γ = 1 := by
    have inj : Function.Injective (FundamentalGroup.map s (i z)) := hi
    apply inj
    rw [map_one]
    exact (map_loop_comp s i z γ).symm.trans ((map_loop_comp j r z γ).trans (hz _))
  exact (congrArg (FundamentalGroup.map k (i z)) hzero).trans (map_one _)

/-- Over the regular open the restriction is a homeomorphism, using only
properness, injectivity there and existence of points in the fibres. -/
theorem simplyConnected_preimage_of_regular {π : Y → X} (hp : IsProperMap π)
    {U : Set X} [SimplyConnectedSpace U] (hi : InjOn π (π ⁻¹' U))
    (hs : ∀ x ∈ U, (π ⁻¹' {x}).Nonempty) : SimplyConnectedSpace ↥(π ⁻¹' U) := by
  have homeo : IsHomeomorph (U.restrictPreimage π) := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨hp.continuous.restrictPreimage, hp.isClosedMap.restrictPreimage U, ?_, ?_⟩
    · exact fun a b h ↦ Subtype.ext (hi a.property b.property (congrArg Subtype.val h))
    · intro x
      obtain ⟨y, hy⟩ := hs x x.property
      change π y = x.val at hy
      exact ⟨⟨y, show π y ∈ U from hy.symm ▸ x.property⟩, Subtype.ext hy⟩
  exact homeo.homeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- No local separation by the omitted set. The hypothesis allows a smaller
exceptional set than a hypersurface. Use the scalar extension theorem on the
characteristic function of a putative separation in a source chart. -/
theorem preconnected_off_analytic [IsManifold 𝓘(ℂ, E) ω Y] {B S : Set Y}
    (hb : IsOpen B) (hc : IsPreconnected B) (hs : IsOpen S) (hd : B ⊆ closure S)
    (h : ∀ y ∈ B, ∃ p : Y → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω p y ∧
      (∃ᶠ z in 𝓝 y, p z ≠ 0) ∧ ∀ᶠ z in 𝓝 y, p z ≠ 0 → z ∈ S) :
    IsPreconnected (B ∩ S) := by
  classical
  intro L R hL hR cover left right
  by_contra bad
  let P := B ∩ S
  have ho : IsOpen P := hb.inter hs
  have hcov : B ⊆ closure (P ∩ L) ∪ closure (P ∩ R) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left cover]
    intro y hy
    exact mem_closure_iff_frequently.mpr (((mem_closure_iff_frequently.mp (hd hy)).and_eventually
      (hb.eventually_mem hy)).mono fun _ hz ↦ ⟨hz.2, hz.1⟩)
  obtain ⟨y, hy, hyl, hyr⟩ := isPreconnected_closed_iff.mp hc _ _ isClosed_closure
    isClosed_closure hcov (left.imp fun _ hz ↦ ⟨hz.1.1, subset_closure hz⟩)
      (right.imp fun _ hz ↦ ⟨hz.1.1, subset_closure hz⟩)
  let u (z : Y) : ℂ := if z ∈ L then 0 else 1
  have vl (z : Y) (hz : z ∈ P ∩ L) : u =ᶠ[𝓝 z] fun _ ↦ 0 :=
    (hL.eventually_mem hz.2).mono fun _ hw ↦ by simp [u, hw]
  have vr (z : Y) (hz : z ∈ P ∩ R) : u =ᶠ[𝓝 z] fun _ ↦ 1 := by
    filter_upwards [(ho.inter hR).mem_nhds hz] with w hw
    exact by simp [u, show w ∉ L from fun hl ↦ bad ⟨w, hw.1, hl, hw.2⟩]
  obtain ⟨p, hp, hn, hps⟩ := h y hy
  let e := chartAt E y
  have he : y ∈ e.source := mem_chart_source E y
  have ht := e.map_source he
  have back : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv he] using (e.continuousAt_symm ht).tendsto
  have inv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm e.target := contMDiffOn_chart_symm
  have ne : ∃ᶠ z in 𝓝 (e y), (p ∘ e.symm) z ≠ 0 := by
    intro hz
    apply hn
    filter_upwards [(e.continuousAt he).eventually hz, e.open_source.mem_nhds he] with t htz hte
    simpa only [Function.comp_apply, e.left_inv hte] using htz
  have an : AnalyticAt ℂ (p ∘ e.symm) (e y) := by
    have hp' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω p (e.symm (e y)) := by rwa [e.left_inv he]
    exact (contMDiffAt_iff_contDiffAt.mp
      (hp'.comp _ (inv.contMDiffAt (e.open_target.mem_nhds ht)))).analyticAt
  have bound : ∀ᶠ z in 𝓝 (e y), (p ∘ e.symm) z ≠ 0 → ‖(u ∘ e.symm) z‖ ≤ 1 := by
    filter_upwards with z _
    simp only [Function.comp_apply, u]
    split <;> simp
  have reg : ∀ᶠ z in 𝓝 (e y), (p ∘ e.symm) z ≠ 0 → AnalyticAt ℂ (u ∘ e.symm) z := by
    filter_upwards [back.eventually hps, back (hb.mem_nhds hy), e.open_target.mem_nhds ht]
      with z hz hzb hzt hnz
    have hzp : e.symm z ∈ P := ⟨hzb, hz hnz⟩
    rcases cover hzp with hl | hr
    · have eq : (u ∘ e.symm) =ᶠ[𝓝 z] fun _ ↦ 0 :=
        (e.continuousAt_symm hzt).eventually (vl _ ⟨hzp, hl⟩)
      exact analyticAt_const.congr eq.symm
    · have eq : (u ∘ e.symm) =ᶠ[𝓝 z] fun _ ↦ 1 :=
        (e.continuousAt_symm hzt).eventually (vr _ ⟨hzp, hr⟩)
      exact analyticAt_const.congr eq.symm
  obtain ⟨g, hg, eq⟩ := exists_analyticAt_of_bounded_off_zero bound an ne reg
  have value {T : Set Y} (hyt : y ∈ closure T) (c : ℂ)
      (hu : ∀ z ∈ T, u =ᶠ[𝓝 z] fun _ ↦ c) : g (e y) = c := by
    refine tendsto_nhds_unique_of_frequently_eq
      (hg.continuousAt.tendsto.comp (e.continuousAt he).tendsto) tendsto_const_nhds ?_
    apply ((mem_closure_iff_frequently.mp hyt).and_eventually (e.open_source.eventually_mem he)).mono
    rintro z ⟨hz, hze⟩
    have hu' : ContinuousAt u z := continuousAt_const.congr (hu _ hz).symm
    have hu'' : ContinuousAt u (e.symm (e z)) := by rwa [e.left_inv hze]
    exact (eq (e z) (hu''.comp (e.continuousAt_symm (e.map_source hze)))).trans
      ((congrArg u (e.left_inv hze)).trans (hu _ hz).self_of_nhds)
  exact zero_ne_one ((value hyl 0 vl).symm.trans (value hyr 1 vr))

omit [TopologicalSpace X] in
/-- For an isolated singularity an ambient coordinate pulled back to the
resolution supplies the needed hypersurface. The coordinate may vary with the
point on the exceptional fibre. -/
theorem preconnected_remove_fibre [IsManifold 𝓘(ℂ, E) ω Y] [FiniteDimensional ℂ A]
    {π : Y → X} {e : X → A} {x : X} {B : Set Y} (hb : IsOpen B) (hc : IsPreconnected B)
    (ha : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, A) ω (e ∘ π)) (hi : Function.Injective e)
    (hd : Dense (π ⁻¹' {x}ᶜ)) : IsPreconnected (B ∩ π ⁻¹' {x}ᶜ) := by
  have ho : IsOpen (π ⁻¹' {x}ᶜ) := by
    have eq : π ⁻¹' {x}ᶜ = (e ∘ π) ⁻¹' {e x}ᶜ := by ext; simp [hi.eq_iff]
    rw [eq]
    exact isClosed_singleton.isOpen_compl.preimage ha.continuous
  apply preconnected_off_analytic (E := E) hb hc ho (fun z _ ↦ hd z)
  intro y _
  let b := (Module.finBasis ℂ A).equivFunL
  have coord : ∃ i, ∃ᶠ z in 𝓝 y, b (e (π z)) i ≠ b (e x) i := by
    by_contra! h
    have h' : ∀ᶠ z in 𝓝 y, ∀ i, b (e (π z)) i = b (e x) i := eventually_all.mpr h
    obtain ⟨z, hz, hz'⟩ := ((mem_closure_iff_frequently.mp (hd y)).and_eventually h').exists
    exact hz (hi (b.injective (funext hz')))
  obtain ⟨i, hn⟩ := coord
  let L : A →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp b.toContinuousLinearMap
  refine ⟨fun z ↦ L (e (π z)) - L (e x), ?_, hn.mono (fun _ hz ↦ sub_ne_zero.mpr hz), ?_⟩
  · have h : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ) ω (fun a ↦ L a - L (e x)) (e (π y)) :=
      contMDiffAt_iff_contDiffAt.mpr (L.contDiff.contDiffAt.sub contDiffAt_const)
    exact h.comp y (ha y)
  · filter_upwards with z hz hzx
    exact hz (sub_eq_zero.mpr (congrArg (L ∘ e) (show π z = x from hzx)))

variable {D F I G P : Type*} [TopologicalSpace D] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [ChartedSpace F D] {W : I → Set Y} {b : I → G → Y → D}

namespace LiftGerm

/-- Continue on an open set whose loops die in the full resolution. No
assumption on loops based at points of the exceptional fibre is needed. -/
theorem continue_on_open [BaireSpace Y] [T2Space D] [Countable G] [Nonempty G]
    {S : Set Y} (hs : IsOpen S) (hc : IsConnected S) (hloop : VanishingLoops S)
    (ho : ∀ i, IsOpen (W i)) (cover : ∀ y, ∃ i, y ∈ W i)
    (hb : ∀ i a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (b i a) (W i))
    (compat : ∀ i j a y, y ∈ W i → y ∈ W j → ∃ c, b i a y = b j c y) :
    ∃ L : Y → D, ∀ y ∈ S, ∃ i a, y ∈ W i ∧ L =ᶠ[𝓝 y] b i a := by
  classical
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc
  let : LocallyPathConnectedSpace S := hs.locallyPathConnectedSpace
  let : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  let R (j : I × Y) := connectedComponentIn (W j.1) j.2
  let B (j : I × Y) := b j.1
  have hr (j : I × Y) : IsOpen (R j) := (ho j.1).connectedComponentIn
  have sub (j : I × Y) : R j ⊆ W j.1 := connectedComponentIn_subset _ _
  have covR : ∀ y, ∃ j, y ∈ R j := by
    intro y
    obtain ⟨j, hj⟩ := cover y
    exact ⟨(j, y), mem_connectedComponentIn hj⟩
  have cov := analytic_covering (b := B) hr (fun _ ↦ isPreconnected_connectedComponentIn) covR
    (fun j c ↦ (hb j.1 c).mono (sub j)) (fun j k c y hj hk ↦
      compat j.1 k.1 c y (sub j hj) (sub k hk))
  obtain ⟨z, hz⟩ := hloop
  obtain ⟨i, hi⟩ := covR z.val
  let a := Classical.arbitrary G
  let incl : C(S, Y) := ⟨_, continuous_subtype_val⟩
  obtain ⟨A, ⟨_, hA⟩, _⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
    (f := incl) (a₀ := z) (e₀ := sectionAt R B i a ⟨z, hi⟩) rfl (by
      rintro _ ⟨γ, rfl⟩
      rw [show FundamentalGroup.map incl z γ = 1 from hz γ]
      exact Subgroup.one_mem _)
  let l := fun w ↦ (A w).germ.value
  refine ⟨Function.extend Subtype.val l (B i a), fun y hy ↦ ?_⟩
  let w : S := ⟨y, hy⟩
  obtain ⟨j, c, hj, he⟩ := (A w).represented
  have hAw : (A w).base = y := congrFun hA w
  refine ⟨j.1, c, hAw ▸ sub j hj, ?_⟩
  apply hs.isOpenMap_subtype_val.nhds_le w
  change ∀ᶠ t in 𝓝 w, Function.extend Subtype.val l (B i a) t.val = B j c t.val
  have hw : A w ∈ sheet R B j c := ⟨hj, he⟩
  filter_upwards [((sheet_open j c (hr j)).preimage A.continuous).mem_nhds hw] with t ht
  have ht' : A t ∈ sheet R B j c := ht
  exact (Subtype.val_injective.extend_apply l (B i a) t).trans
    ((congrArg Germ.value ht'.2).trans (congrArg (B j c) (congrFun hA t)))

/-- On the dense open, analytic uniqueness chooses a single translate on
each connected punctured chart. Continuity gives equality of all such choices
on overlaps, including the removed set. -/
theorem extend_over_dense [BaireSpace Y] [T2Space D] [Countable G]
    {V S : Set Y} (hv : IsOpen V) (hs : IsOpen S) (hd : Dense S)
    (hc : ∀ B ⊆ V, IsOpen B → IsConnected B → IsPreconnected (B ∩ S))
    (ho : ∀ i, IsOpen (W i)) (cover : ∀ y, ∃ i, y ∈ W i)
    (hb : ∀ i a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (b i a) (W i))
    (compat : ∀ i j a y, y ∈ W i → y ∈ W j → ∃ c, b i a y = b j c y)
    {L : Y → D} (hl : ∀ y ∈ V ∩ S, ∃ i a, y ∈ W i ∧ L =ᶠ[𝓝 y] b i a) :
    ∃ M : Y → D, EqOn M L (V ∩ S) ∧ ∀ y ∈ V, ∃ i a, y ∈ W i ∧ M =ᶠ[𝓝 y] b i a := by
  classical
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  have an : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω L (V ∩ S) := by
    intro y hy
    obtain ⟨i, a, hi, he⟩ := hl y hy
    exact (((hb i a).contMDiffAt ((ho i).mem_nhds hi)).congr_of_eventuallyEq he).contMDiffWithinAt
  have atPoint : ∀ y ∈ V, ∃ i a, y ∈ W i ∧ ∀ᶠ z in 𝓝 y, z ∈ S → L z = b i a z := by
    intro y hy
    obtain ⟨i, hi⟩ := cover y
    obtain ⟨B, ⟨hB, hyB, hBc⟩, hsub⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
      ((hv.inter (ho i)).mem_nhds ⟨hy, hi⟩)
    have hne := mem_closure_iff.mp (hd y) B hB hyB
    obtain ⟨a, he⟩ := analytic_translate (hB.inter hs) ⟨hne, hc B (fun _ hz ↦ (hsub hz).1) hB hBc⟩
      (an.mono (fun _ hz ↦ ⟨(hsub hz.1).1, hz.2⟩))
      (fun c ↦ (hb i c).mono (fun _ hz ↦ (hsub hz.1).2)) (by
        intro z hz
        obtain ⟨j, c, hj, hjc⟩ := hl z ⟨(hsub hz.1).1, hz.2⟩
        obtain ⟨a, ha⟩ := compat j i c z hj (hsub hz.1).2
        exact ⟨a, hjc.self_of_nhds.trans ha⟩)
    exact ⟨i, a, hi, (hB.eventually_mem hyB).mono fun _ hz hzs ↦ he ⟨hz, hzs⟩⟩
  choose i a hi hiL using atPoint
  let M (y : Y) := if h : y ∈ V then b (i y h) (a y h) y else L y
  have val (y) (h : y ∈ V) : M y = b (i y h) (a y h) y := by simp [M, h]
  refine ⟨M, fun y hy ↦ (val y hy.1).trans ((hiL y hy.1).self_of_nhds hy.2).symm, ?_⟩
  intro y hy
  refine ⟨i y hy, a y hy, hi y hy, ?_⟩
  filter_upwards [hv.mem_nhds hy, (ho _).mem_nhds (hi y hy), (hiL y hy).eventually_nhds]
    with z hz hzi he
  refine (val z hz).trans (tendsto_nhds_unique_of_frequently_eq
    ((hb _ _).continuousOn.continuousAt ((ho _).mem_nhds (hi z hz)))
    ((hb _ _).continuousOn.continuousAt ((ho _).mem_nhds hzi)) ?_)
  apply (mem_closure_iff_frequently.mp (hd z)).mp
  filter_upwards [hiL z hz, he] with w hw hw' hws
  exact (hw hws).symm.trans (hw' hws)

end LiftGerm

/-- The topology needed at just one point in one of the local models. The last
case uses the topology of the puncture and leaves the topology of the exceptional
fibre and of the ambient resolution unrestricted. -/
def AtlasPoint (p : C(Y, X)) (R : Set X) (x : X) : Prop :=
  x ∈ R ∨ FibreAssembly (p ⁻¹' {x}) ∨
    (∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsConnected U ∧ LocalComparison p U) ∨
    (x ∉ R ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U \ {x} ⊆ R ∧ SimplyConnectedSpace ↥(U \ {x}))

/-- Analytic and resolution data of one base patch. There is no topology
comparison in this structure and no period lift on the base. -/
structure ResolutionPatch (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F D]
    (e : X → A) (R : Set X) (π : Y → X) (period : X → P) (q : D → P)
    (H : Set (TangentBundle 𝓘(ℂ, F) D)) (W : I → Set Y) (f : I → Y → D) : Prop where
  embed : IsEmbedding e
  regular : IsOpen R
  dense : Dense R
  normal : ScalarRemovable e R
  inverse : RegularInverse E e π R
  proper : IsProperMap π
  analytic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, A) ω (e ∘ π)
  inj : InjOn π (π ⁻¹' R)
  dense_up : Dense (π ⁻¹' R)
  opens : ∀ i, IsOpen (W i)
  covers : ∀ y, ∃ i, y ∈ W i
  branches : ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (f i) (W i)
  projects : ∀ i y, y ∈ W i → q (f i y) = period (π y)
  horizontal : ∀ i (v : TangentBundle 𝓘(ℂ, E) Y), v.proj ∈ W i →
    tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (f i) v ∈ H

variable {e : X → A} {R U : Set X} {π : Y → X} {q : D → P} {period : X → P}
  {H : Set (TangentBundle 𝓘(ℂ, F) D)} {f : I → Y → D}

open LiftGerm

/-- The punctured route requires neither injectivity on π₁ nor a section
through a singular point. A local equation for the omitted fibre is derived
from the analytic map to the ambient space. -/
theorem ResolutionPatch.punctured [FiniteDimensional ℂ A] [IsManifold 𝓘(ℂ, E) ω Y]
    [BaireSpace Y] [T2Space D] [Countable G] [Nonempty G]
    (m : ResolutionPatch E F e R π period q H W f) {x : X} (hx : x ∉ R)
    (hu : IsOpen U) (hreg : U \ {x} ⊆ R) [SimplyConnectedSpace ↥(U \ {x})]
    (hb : ∀ i a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (b i a) (W i))
    (compat : ∀ i j a y, y ∈ W i → y ∈ W j → ∃ c, b i a y = b j c y) :
    ∃ M : Y → D, ∀ y ∈ π ⁻¹' U, ∃ i a, y ∈ W i ∧ M =ᶠ[𝓝 y] b i a := by
  let : T1Space X := m.embed.t1Space
  have sc := simplyConnected_preimage_of_regular m.proper
    (m.inj.mono (preimage_mono hreg)) (by
      intro z hz
      obtain ⟨s, _, he⟩ := m.inverse z (hreg hz)
      exact ⟨s (e z), he.self_of_nhds⟩)
  let S := π ⁻¹' (U \ {x})
  have hc : IsConnected S := isConnected_iff_connectedSpace.mpr inferInstance
  have hzero : VanishingLoops S := by
    obtain ⟨z, hz⟩ := hc.nonempty
    refine ⟨⟨z, hz⟩, fun γ ↦ ?_⟩
    rw [Subsingleton.elim γ 1, map_one]
  have op : IsOpen (π ⁻¹' (U \ {x})) := (hu.sdiff isClosed_singleton).preimage m.proper.continuous
  obtain ⟨L, hL⟩ := continue_on_open op hc hzero m.opens m.covers hb compat
  have hd : Dense (π ⁻¹' {x}ᶜ) := m.dense_up.mono (preimage_mono (by
    intro z hz he
    exact hx ((show z = x from he) ▸ hz)))
  obtain ⟨M, _, hm⟩ := extend_over_dense (hu.preimage m.proper.continuous)
    (isClosed_singleton.isOpen_compl.preimage m.proper.continuous) hd
    (fun _ _ hB hcB ↦ preconnected_remove_fibre hB hcB.isPreconnected m.analytic m.embed.injective hd)
    m.opens m.covers hb compat (L := L) hL
  exact ⟨M, hm⟩

private theorem tangent_congr_at {l k : Y → D} (v : TangentBundle 𝓘(ℂ, E) Y)
    (hn : l =ᶠ[𝓝 v.proj] k) : tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) l v = tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) k v := by
  have h := tangentMapWithin_congr (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, F)) (f := l) (f₁ := k)
    (s := {z | l z = k z}) (fun _ hz ↦ hz) v hn.self_of_nhds
  have hs : {z | l z = k z} ∈ 𝓝 v.proj := hn
  unfold tangentMapWithin at h
  rw [mfderivWithin_of_mem_nhds hs, mfderivWithin_of_mem_nhds hs] at h
  exact h

section Descent

variable [T2Space Y] [T35Space D] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ω D]
  [Countable G] [Group G] [MulAction G D]

/-- Descend on the *whole* chosen open, keeping all given germs up to the
group action. Only the period on the base has a finiteness hypothesis. -/
theorem ResolutionPatch.descend (m : ResolutionPatch E F e R π period q H W f)
    (hfin : ∀ p, (period ⁻¹' {p}).Finite)
    (orbit : ∀ d d', q d = q d' ↔ ∃ a : G, d = a • d')
    (ha : ∀ a : G, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (fun d : D ↦ a • d))
    (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(ℂ, F) 𝓘(ℂ, F) (fun d : D ↦ a • d)) H H)
    (hu : IsOpen U) {L : Y → D}
    (hl : ∀ y ∈ π ⁻¹' U, ∃ i, ∃ a : G, y ∈ W i ∧ L =ᶠ[𝓝 y] fun z ↦ a • f i z) :
    ∃ g : X → D, PeriodChart E F e π period q H U g ∧ EqOn (g ∘ π) L (π ⁻¹' U) := by
  have hc := m.normal.connected m.embed.continuous m.dense m.regular m.proper m.inverse m.inj m.dense_up
  have an : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω L (π ⁻¹' U) := by
    intro y hy
    obtain ⟨i, a, hi, eq⟩ := hl y hy
    have h := ((ha a).comp_contMDiffOn (m.branches i)).contMDiffAt ((m.opens i).mem_nhds hi)
    exact (h.congr_of_eventuallyEq eq).contMDiffWithinAt
  have proj (y) (hy : y ∈ π ⁻¹' U) : q (L y) = period (π y) := by
    obtain ⟨i, a, hi, he⟩ := hl y hy
    exact ((orbit _ _).mpr ⟨a, he.self_of_nhds⟩).trans (m.projects i _ hi)
  let r : C(↥(π ⁻¹' U), U) := ⟨U.restrictPreimage π, m.proper.continuous.restrictPreimage⟩
  have hr : ∀ t, IsConnected (r ⁻¹' {t}) :=
    connected_restrict_fibre ⟨π, m.proper.continuous⟩ hu (fun t _ ↦ hc t)
  have hq : IsQuotientMap r := (m.proper.isClosedMap.restrictPreimage U).isQuotientMap r.continuous
    (fun t ↦ (hr t).nonempty)
  let l : C(↥(π ⁻¹' U), D) := ⟨_, an.continuousOn.domRestrict⟩
  have fac : Function.FactorsThrough l r := by
    refine factor_through_orbits r l q (fun x ↦ period x.val) hr (fun z ↦ proj _ z.property) ?_
    intro z
    apply (countable_range (fun a : G ↦ a • l z)).mono
    intro d hd
    obtain ⟨a, he⟩ := (orbit d (l z)).mp hd
    exact ⟨a, he.symm⟩
  choose s hs using fun x ↦ (hc x).nonempty
  let g := L ∘ s
  have eq : EqOn (g ∘ π) L (π ⁻¹' U) := by
    intro y hy
    have hsy : π (s (π y)) = π y := hs _
    exact fac (a := ⟨s (π y), show π (s (π y)) ∈ U from hsy.symm ▸ (show π y ∈ U from hy)⟩)
      (b := ⟨y, hy⟩) (Subtype.ext hsy)
  have cg : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.mpr
    (hq.continuous_iff.mpr (l.continuous.congr (fun z ↦ (eq z.property).symm)))
  have base (x) (hx : x ∈ U) : q (g x) = period x := by
    have h : π (s x) = x := hs _
    exact (proj (s x) (show π (s x) ∈ U from h.symm ▸ hx)).trans (congrArg period h)
  have up := an.congr eq
  have openUp := hu.preimage m.proper.continuous
  refine ⟨g, ⟨hu, ?_, base, finite_lift_fibres_on id U period q g (fun _ _ _ _ h ↦ h) hfin base,
    up, ?_⟩, eq⟩
  · intro x hx
    refine m.normal.map_germ m.embed.continuous m.dense hu cg ?_ hx
    intro z hz hzr
    obtain ⟨t, ht, he⟩ := m.inverse z hzr
    have hz' : π (t (e z)) ∈ U := (show π (t (e z)) = z from he.self_of_nhds).symm ▸ hz
    exact ⟨(g ∘ π) ∘ t, (up.contMDiffAt (openUp.mem_nhds hz')).comp _ ht, he.symm.fun_comp g⟩
  · intro v hv
    obtain ⟨i, a, hi, he⟩ := hl v.proj hv
    have df := ((m.branches i).contMDiffAt ((m.opens i).mem_nhds hi)).mdifferentiableAt (by simp)
    have eg : g ∘ π =ᶠ[𝓝 v.proj] L := (openUp.eventually_mem hv).mono (fun _ h ↦ eq h)
    rw [tangent_congr_at v (eg.trans he)]
    change tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) ((fun d : D ↦ a • d) ∘ f i) v ∈ H
    rw [tangentMap_comp_at v ((ha a _).mdifferentiableAt (by simp)) df]
    exact hinv a (m.horizontal i v hi)

/-- A neighbourhood of a single marked base point. The topology is used
only in this chart. Over the regular locus, shrinking one original branch
by closedness of the resolution suffices. -/
theorem ResolutionPatch.chart_at [FiniteDimensional ℂ A] [IsManifold 𝓘(ℂ, E) ω Y]
    [BaireSpace Y] (m : ResolutionPatch E F e R π period q H W f)
    (hfin : ∀ p, (period ⁻¹' {p}).Finite)
    (orbit : ∀ d d', q d = q d' ↔ ∃ a : G, d = a • d')
    (ha : ∀ a : G, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (fun d : D ↦ a • d))
    (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(ℂ, F) 𝓘(ℂ, F) (fun d : D ↦ a • d)) H H)
    {x : X} (hx : AtlasPoint ⟨π, m.proper.continuous⟩ R x) :
    ∃ V : Set X, x ∈ V ∧ ∃ g : X → D, PeriodChart E F e π period q H V g ∧
      ∀ y ∈ π ⁻¹' V, ∃ i, ∃ a : G, y ∈ W i ∧ g ∘ π =ᶠ[𝓝 y] (fun z ↦ a • f i z) := by
  have hc := m.normal.connected m.embed.continuous m.dense m.regular m.proper m.inverse m.inj m.dense_up
  obtain ⟨y, hy⟩ := (hc x).nonempty
  change π y = x at hy
  subst x
  obtain ⟨i, hi⟩ := m.covers y
  let b := fun j (a : G) (z : Y) ↦ a • f j z
  have hb : ∀ j a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (b j a) (W j) := fun j a ↦
    (ha a).comp_contMDiffOn (m.branches j)
  have compat : ∀ j k a z, z ∈ W j → z ∈ W k → ∃ c, b j a z = b k c z := by
    intro j k a z hj hk
    apply (orbit _ _).mp
    exact ((orbit _ _).mpr ⟨a, rfl⟩).trans ((m.projects j z hj).trans (m.projects k z hk).symm)
  have cont : ∃ V : Set X, IsOpen V ∧ π y ∈ V ∧ ∃ L : Y → D,
      ∀ z ∈ π ⁻¹' V, ∃ j a, z ∈ W j ∧ L =ᶠ[𝓝 z] b j a := by
    rcases hx with hreg | hfib | ⟨V, hv, hy, hconn, hcomp⟩ | ⟨hxr, V, hv, hy, hsub, sc⟩
    · have sub : π ⁻¹' {π y} ⊆ W i := by
        intro z hz
        have he : π z = π y := hz
        exact (m.inj (show π z ∈ R from he.symm ▸ hreg) hreg he).symm ▸ hi
      obtain ⟨V, hv, hy, hsub⟩ := shrink_under_closed_map m.proper.isClosedMap (m.opens i) sub
      exact ⟨V, hv, hy, b i 1, fun _ hz ↦ ⟨i, 1, hsub hz, .rfl⟩⟩
    · obtain ⟨V, hv, hy, _, L, _, hl⟩ := continue_near_fibre m.proper (y₀ := y) hfib
        univ_mem m.opens m.covers hb compat i 1 hi
      exact ⟨V, hv, hy, L, hl⟩
    · have conn := connected_resolution_preimage π V m.proper.isClosedMap hconn (fun z _ ↦ hc z)
      exact ⟨V, hv, hy, continue_on_open (hv.preimage m.proper.continuous) conn
        hcomp.vanishing m.opens m.covers hb compat⟩
    · exact ⟨V, hv, hy, m.punctured hxr hv hsub hb compat⟩
  obtain ⟨V, hv, hy, L, hl⟩ := cont
  obtain ⟨g, hg, he⟩ := m.descend hfin orbit ha hinv hv hl
  refine ⟨V, hy, g, hg, ?_⟩
  intro z hz
  obtain ⟨j, a, hj, hj'⟩ := hl z hz
  have eg : g ∘ π =ᶠ[𝓝 z] L := ((hv.preimage m.proper.continuous).eventually_mem hz).mono
    (fun _ hw ↦ he hw)
  exact ⟨j, a, hj, eg.trans hj'⟩

end Descent

/-! ## Open subsets of a common atlas -/

/-- A chart expressed entirely on the original atlas. The ambient coordinates
are used only on the open set. Transversality is tested on arbitrary smooth
open parametrizations, with no density or factorization condition on them. -/
structure OpenPeriodChart (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F D]
    (e : X → A) (period : X → P) (q : D → P) (H : Set (TangentBundle 𝓘(ℂ, F) D))
    (V : Set X) (g : X → D) : Prop where
  isOpen : IsOpen V
  continuous : ContinuousOn g V
  analytic : ∀ x ∈ V, AmbientGerm F e g x
  projects : ∀ x ∈ V, q (g x) = period x
  finite : ∀ d, (V ∩ g ⁻¹' {d}).Finite
  discrete : ∀ d, IsDiscrete (V ∩ g ⁻¹' {d})
  horizontal : ∀ (B T : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace T]
    [ChartedSpace B T] [IsManifold 𝓘(ℂ, B) 1 T] (O : Set T) (t : T → X),
    IsOpen O → ContinuousOn t O → (∀ Z ⊆ O, IsOpen Z → IsOpen (t '' Z)) →
    ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, A) ω (e ∘ t) O → MapsTo t O V →
    ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, F) ω (g ∘ t) O ∧ ∀ v : TangentBundle 𝓘(ℂ, B) T,
      v.proj ∈ O → tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) (g ∘ t) v ∈ H

section Include

variable {R₀ V₀ : Set ↥U} {π₀ : Y → ↥U} {g : X → D}

/-- Pass through the open inclusion, including the smooth test maps. The
ambient embedding and lift can be arbitrary outside their domains. -/
theorem PeriodChart.open_inclusion [IsManifold 𝓘(ℂ, F) ω D]
    (m : ResolutionPatch E F (e ∘ Subtype.val) R₀ π₀ (period ∘ Subtype.val) q H W f)
    (hU : IsOpen U) (hH : IsClosed H) (x₀ : U)
    (c : PeriodChart E F (e ∘ Subtype.val) π₀ (period ∘ Subtype.val) q H V₀ (g ∘ Subtype.val)) :
    OpenPeriodChart F e period q H (Subtype.val '' V₀) g := by
  classical
  let : T1Space ↥U := m.embed.t1Space
  have an (x) (hx : x ∈ Subtype.val '' V₀) : AmbientGerm F e g x := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨r, hr, he⟩ := c.analytic z hz
    exact ⟨r, hr, hU.isOpenMap_subtype_val.nhds_le z he⟩
  have fibres (d : D) : (Subtype.val '' V₀) ∩ g ⁻¹' {d} =
      Subtype.val '' (V₀ ∩ (g ∘ Subtype.val) ⁻¹' {d}) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hd⟩
      exact ⟨z, ⟨hz, hd⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hd⟩
  refine ⟨hU.isOpenMap_subtype_val _ c.isOpen, ?_, an, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, he⟩ := an _ ⟨z, hz, rfl⟩
    have ce : ContinuousAt e z.val := by
      change Tendsto e (𝓝 z.val) (𝓝 (e z.val))
      rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq z, tendsto_map'_iff]
      exact m.embed.continuous.continuousAt
    exact ((hr.continuousAt.comp ce).congr he.symm).continuousWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    exact c.projects _ hz
  · intro d
    rw [fibres]
    exact (c.finite d).image _
  · intro d
    rw [fibres]
    exact (c.discrete d).image IsInducing.subtypeVal
  · intro B T _ _ _ _ _ O t hO ht hop hat hm
    let s (z : T) : U := if h : t z ∈ U then ⟨t z, h⟩ else x₀
    have eq : EqOn (Subtype.val ∘ s) t O := by
      intro z hz
      obtain ⟨x, _, he⟩ := hm hz
      have hx : t z ∈ U := he ▸ x.property
      simp [s, hx]
    have cs : ContinuousOn s O := IsInducing.subtypeVal.continuousOn_iff.mpr (ht.congr eq)
    have os : ∀ Z ⊆ O, IsOpen Z → IsOpen (s '' Z) := by
      intro Z hZ hz
      rw [hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, image_image]
      change IsOpen ((Subtype.val ∘ s) '' Z)
      rw [image_congr (eq.mono hZ)]
      exact hop Z hZ hz
    have ms : MapsTo s O V₀ := by
      intro z hz
      obtain ⟨x, hx, hxe⟩ := hm hz
      exact (show x = s z from Subtype.ext (hxe.trans (eq hz).symm)) ▸ hx
    have as' : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, A) ω ((e ∘ Subtype.val) ∘ s) O :=
      hat.congr (fun _ hz ↦ congrArg e (eq hz))
    obtain ⟨hs, hs'⟩ := c.smooth_open m.proper.continuous hH m.inverse m.dense hO cs os as' ms
    have eq' : EqOn (g ∘ t) ((g ∘ Subtype.val) ∘ s) O := fun _ hz ↦ congrArg g (eq hz).symm
    refine ⟨hs.congr eq', fun v hv ↦ ?_⟩
    have he : g ∘ t =ᶠ[𝓝 v.proj] (g ∘ Subtype.val) ∘ s :=
      (hO.eventually_mem hv).mono (fun _ h ↦ eq' h)
    rw [tangent_congr_at v he]
    exact hs' v hv

/-- The resulting chart retains its full pullback, including at singular
points. The only finiteness required is finiteness of the original period. -/
theorem ResolutionPatch.open_chart [T2Space Y] [BaireSpace Y] [IsManifold 𝓘(ℂ, E) ω Y]
    [FiniteDimensional ℂ A] [T35Space D] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ω D]
    [Countable G] [Group G] [MulAction G D]
    (m : ResolutionPatch E F (e ∘ Subtype.val) R₀ π₀ (period ∘ Subtype.val) q H W f)
    (hU : IsOpen U) (hfin : ∀ p, (period ⁻¹' {p}).Finite)
    (orbit : ∀ d d', q d = q d' ↔ ∃ a : G, d = a • d')
    (ha : ∀ a : G, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (fun d : D ↦ a • d))
    (hH : IsClosed H) (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(ℂ, F) 𝓘(ℂ, F) (fun d : D ↦ a • d)) H H)
    {x : U} (hx : AtlasPoint ⟨π₀, m.proper.continuous⟩ R₀ x) :
    ∃ (V : Set X) (g : X → D), x.val ∈ V ∧ V ⊆ U ∧ OpenPeriodChart F e period q H V g ∧
      PeriodChart E F (e ∘ Subtype.val) π₀ (period ∘ Subtype.val) q H (Subtype.val ⁻¹' V)
        (g ∘ Subtype.val) ∧
      ∀ y, (π₀ y).val ∈ V → ∃ i, ∃ a : G, y ∈ W i ∧
        (g ∘ Subtype.val) ∘ π₀ =ᶠ[𝓝 y] (fun z ↦ a • f i z) := by
  have fin (p : P) : ((period ∘ (Subtype.val : U → X)) ⁻¹' {p}).Finite :=
    (hfin p).preimage (f := (Subtype.val : U → X)) Subtype.val_injective.injOn
  obtain ⟨V, hv, l, c, hl⟩ := m.chart_at fin orbit ha hinv hx
  let g := Function.extend Subtype.val l (fun _ ↦ l x)
  have he : g ∘ (Subtype.val : U → X) = l :=
    funext (fun z ↦ Subtype.val_injective.extend_apply l (fun _ : X ↦ l x) z)
  have c' : PeriodChart E F (e ∘ Subtype.val) π₀ (period ∘ Subtype.val) q H V
      (g ∘ Subtype.val) := he.symm ▸ c
  have eq := preimage_image_eq V (Subtype.val_injective : Function.Injective (Subtype.val : U → X))
  refine ⟨Subtype.val '' V, g, ⟨x, hv, rfl⟩, ?_, c'.open_inclusion m hU hH x, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  · rw [eq]
    exact c'
  · intro y hy
    have hy' : π₀ y ∈ Subtype.val ⁻¹' (Subtype.val '' V) := hy
    rw [eq] at hy'
    rw [he]
    exact hl y hy'

end Include

variable {J Arrow : Type*}

/-- This is independent of all choices of local resolutions. It applies also
to charts made in different runs or different refinements, and to overlaps
by taking `x = z`. -/
theorem OpenPeriodChart.same_orbit [SMul G D] {A' : Type*} [NormedAddCommGroup A']
    [NormedSpace ℂ A'] {e' : X → A'} {V : Set X} {g g' : X → D}
    (c : OpenPeriodChart F e period q H U g) (c' : OpenPeriodChart F e' period q H V g')
    (orbit : ∀ d d', q d = q d' → ∃ a : G, d = a • d')
    {x z : X} (hx : x ∈ U) (hz : z ∈ V) (he : period x = period z) :
    ∃ a : G, g x = a • g' z :=
  orbit _ _ ((c.projects x hx).trans (he.trans (c'.projects z hz).symm))

universe uTest vTest

/-- The atlas conclusion. The index `k` of a lifted chart need not be the
index of the original ambient chart. The two endpoints of an arrow are
quantified independently over *all* resulting charts. -/
structure AnalyticOpenCover (G : Type*) [SMul G D] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F D] {K : Type*} {A' : J → Type*}
    [∀ j, NormedAddCommGroup (A' j)] [∀ j, NormedSpace ℂ (A' j)]
    (dom : J → Set X) (coord : ∀ j, X → A' j) (period : X → P) (q : D → P)
    (H : Set (TangentBundle 𝓘(ℂ, F) D)) (src dst : Arrow → X)
    (sel : K → J) (V : K → Set X) (g : K → X → D) : Prop where
  covers : ⋃ k, V k = univ
  refines : ∀ k, V k ⊆ dom (sel k)
  charts : ∀ k, OpenPeriodChart.{_, _, _, _, _, uTest, vTest} F (coord (sel k)) period q H (V k) (g k)
  overlaps : ∀ k l x, x ∈ V k → x ∈ V l → ∃ a : G, g k x = a • g l x
  arrows : ∀ r k l, src r ∈ V k → dst r ∈ V l → ∃ a : G, g k (src r) = a • g l (dst r)

section Atlas

variable {A' E' Y' I' : J → Type*} [∀ j, NormedAddCommGroup (A' j)]
  [∀ j, NormedSpace ℂ (A' j)] [∀ j, NormedAddCommGroup (E' j)]
  [∀ j, NormedSpace ℂ (E' j)] [∀ j, TopologicalSpace (Y' j)] [∀ j, ChartedSpace (E' j) (Y' j)]
  {dom : J → Set X} {coord : ∀ j, X → A' j} {reg : ∀ j, Set ↥(dom j)}
  {res : ∀ j, Y' j → ↥(dom j)} {opens : ∀ j, I' j → Set (Y' j)}
  {branch : ∀ j, I' j → Y' j → D}

/-- To obtain the compatibility of the quotient period, one upstairs
comparison per arrow suffices. No comparison is demanded between every pair
of local branches or between every pair of preimages. -/
theorem period_eq_of_arrow_witness [SMul G D]
    (models : ∀ j, ResolutionPatch (E' j) F (coord j ∘ Subtype.val) (reg j) (res j)
      (period ∘ Subtype.val) q H (opens j) (branch j))
    (inv : ∀ (a : G) (d : D), q (a • d) = q d) (src dst : Arrow → X)
    (witness : ∀ r, ∃ (j k : J) (y : Y' j) (z : Y' k) (i : I' j) (l : I' k) (a : G),
      (res j y).val = src r ∧ (res k z).val = dst r ∧ y ∈ opens j i ∧ z ∈ opens k l ∧
      branch j i y = a • branch k l z) : ∀ r, period (src r) = period (dst r) := by
  intro r
  obtain ⟨j, k, y, z, i, l, a, hy, hz, hiy, hlz, he⟩ := witness r
  rw [← hy, ← hz]
  exact ((models j).projects _ _ hiy).symm.trans ((congrArg q he).trans
    ((inv a _).trans ((models k).projects _ _ hlz)))

/-- Multi-chart form of the criterion. Ambient spaces, resolutions and
branch families may all vary with `j`. Only one suitable patch per point is
needed. The last two conclusions keep the analytic horizontal pullback and
its germ-by-germ comparison with the original resolution branches. -/
theorem resolution_atlas [∀ j, T2Space (Y' j)] [∀ j, BaireSpace (Y' j)]
    [∀ j, IsManifold 𝓘(ℂ, E' j) ω (Y' j)] [∀ j, FiniteDimensional ℂ (A' j)]
    [T35Space D] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ω D]
    [Countable G] [Group G] [MulAction G D] (src dst : Arrow → X)
    (hdom : ∀ j, IsOpen (dom j))
    (models : ∀ j, ResolutionPatch (E' j) F (coord j ∘ Subtype.val) (reg j) (res j)
      (period ∘ Subtype.val) q H (opens j) (branch j))
    (cover : ∀ x, ∃ (j : J) (hx : x ∈ dom j),
      AtlasPoint ⟨res j, (models j).proper.continuous⟩ (reg j) ⟨x, hx⟩)
    (hfin : ∀ p, (period ⁻¹' {p}).Finite) (harrow : ∀ r, period (src r) = period (dst r))
    (orbit : ∀ d d', q d = q d' ↔ ∃ a : G, d = a • d')
    (ha : ∀ a : G, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (fun d : D ↦ a • d))
    (hH : IsClosed H) (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(ℂ, F) 𝓘(ℂ, F) (fun d : D ↦ a • d)) H H) :
    ∃ (sel : X → J) (V : X → Set X) (g : X → X → D),
      AnalyticOpenCover G F dom coord period q H src dst sel V g ∧
      (∀ x, x ∈ V x) ∧
      ∀ x, PeriodChart (E' (sel x)) F (coord (sel x) ∘ Subtype.val) (res (sel x))
          (period ∘ Subtype.val) q H (Subtype.val ⁻¹' V x) (g x ∘ Subtype.val) ∧
        ∀ y, (res (sel x) y).val ∈ V x → ∃ i, ∃ a : G, y ∈ opens (sel x) i ∧
          (g x ∘ Subtype.val) ∘ res (sel x) =ᶠ[𝓝 y] (fun z ↦ a • branch (sel x) i z) := by
  choose sel hx ht using cover
  choose V g hv sub charts pull germs using fun x ↦
    (models (sel x)).open_chart (hdom _) hfin orbit ha hH hinv (ht x)
  have same : ∀ d d', q d = q d' → ∃ a : G, d = a • d' := fun _ _ ↦ (orbit _ _).mp
  refine ⟨sel, V, g, ⟨?_, sub, charts, ?_, ?_⟩, hv, fun x ↦ ⟨pull x, germs x⟩⟩
  · exact eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hv x⟩
  · exact fun k l _ hk hl ↦ (charts k).same_orbit (charts l) same hk hl rfl
  · exact fun r k l hk hl ↦ (charts k).same_orbit (charts l) same hk hl (harrow r)

end Atlas

section Changes

/-- An analytic change of ambient coordinates transports a germ on the
embedded space by composition of local representatives. -/
theorem AmbientGerm.change {A' : Type*} [NormedAddCommGroup A'] [NormedSpace ℂ A']
    {e' : X → A'} {g : X → D} {x : X} (hg : AmbientGerm F e g x)
    (ht : AmbientGerm A e' e x) : AmbientGerm F e' g x := by
  obtain ⟨r, hr, eq⟩ := hg
  obtain ⟨s, hs, es⟩ := ht
  have he : e x = s (e' x) := es.self_of_nhds
  rw [he] at hr
  refine ⟨r ∘ s, hr.comp _ hs, ?_⟩
  filter_upwards [eq, es] with z hz hez
  exact hz.trans (congrArg r hez)

variable {A' : J → Type*} [∀ j, NormedAddCommGroup (A' j)] [∀ j, NormedSpace ℂ (A' j)]
  {dom : J → Set X} {coord : ∀ j, X → A' j} {K : Type*} {src dst : Arrow → X}
  {sel : K → J} {V : K → Set X} {g : K → X → D} [SMul G D]

/-- Compatibility of the ambient charts of the base alone. -/
def AnalyticCoordinates (dom : J → Set X) (coord : ∀ j, X → A' j) : Prop :=
  ∀ i j x, x ∈ dom i → x ∈ dom j → AmbientGerm (A' i) (coord j) (coord i) x

/-- A descended germ is analytic in every compatible chart through the
point, even when that chart uses a different resolution. -/
theorem AnalyticOpenCover.analytic_in
    (c : AnalyticOpenCover G F dom coord period q H src dst sel V g)
    (a : AnalyticCoordinates dom coord) (k : K) (j : J) (x : X) (hx : x ∈ V k) (hj : x ∈ dom j) :
    AmbientGerm F (coord j) (g k) x :=
  ((c.charts k).analytic x hx).change (a _ _ x (c.refines _ hx) hj)

/-- Smooth tests can use a different ambient chart at every point. -/
theorem AnalyticOpenCover.smooth_test {B : Type uTest} {T : Type vTest}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace T] [ChartedSpace B T]
    [IsManifold 𝓘(ℂ, B) 1 T]
    (c : AnalyticOpenCover.{uTest, vTest} G F dom coord period q H src dst sel V g)
    (a : AnalyticCoordinates dom coord) {k : K} {O : Set T} {t : T → X}
    (ho : IsOpen O) (ht : ContinuousOn t O) (hop : ∀ Z ⊆ O, IsOpen Z → IsOpen (t '' Z))
    (han : ∀ z ∈ O, ∃ j, t z ∈ dom j ∧
      ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, A' j) ω (coord j ∘ t) z) (hm : MapsTo t O (V k)) :
    ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, F) ω (g k ∘ t) O ∧ ∀ v : TangentBundle 𝓘(ℂ, B) T,
      v.proj ∈ O → tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) (g k ∘ t) v ∈ H := by
  refine (c.charts k).horizontal B T O t ho ht hop ?_ hm
  intro z hz
  obtain ⟨j, hj, hd⟩ := han z hz
  obtain ⟨r, hr, he⟩ := a (sel k) j _ (c.refines k (hm hz)) hj
  exact ((hr.comp z hd).congr_of_eventuallyEq
    ((ht.continuousAt (ho.mem_nhds hz)).eventually he)).contMDiffWithinAt

end Changes
end Q478.Res
