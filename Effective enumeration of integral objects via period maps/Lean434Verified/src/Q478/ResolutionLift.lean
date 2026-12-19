import Q478.ResCover
import Q478.ResIntegration
import Q478.ResKlt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Germ
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Theorem 6.1, continuation and descent from local charts

Over the entire resolution we take the germs of the allowed translates of the local
lifts. Distinct translates defining the same function on a chart give just one sheet.
This permits stabilizers, including at points where two different germs have equal value.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Q478.Res
namespace LiftGerm

variable {Y D I G : Type*} [TopologicalSpace Y] (W : I → Set Y) (b : I → G → Y → D)

/-- The space of germs represented by one of the specified local branches. -/
structure Point where
  base : Y
  germ : Germ (𝓝 base) D
  represented : ∃ i a, base ∈ W i ∧ germ = (b i a : Germ (𝓝 base) D)

/-- The section of the germ space defined by a branch. -/
def sectionAt (i : I) (a : G) (y : W i) : Point W b :=
  ⟨y, b i a, i, a, y.property, rfl⟩

instance : TopologicalSpace (Point W b) :=
  ⨆ i, ⨆ a, TopologicalSpace.coinduced (sectionAt W b i a) inferInstance

variable {W b}

theorem open_iff {S : Set (Point W b)} :
    IsOpen S ↔ ∀ i a, IsOpen (sectionAt W b i a ⁻¹' S) := by
  change IsOpen[⨆ i, ⨆ a, TopologicalSpace.coinduced (sectionAt W b i a) _] S ↔ _
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- All germs recorded on one particular branch. -/
def sheet (W : I → Set Y) (b : I → G → Y → D) (i : I) (a : G) : Set (Point W b) :=
  {z | z.base ∈ W i ∧ z.germ = (b i a : Germ (𝓝 z.base) D)}

theorem sheet_open (i : I) (a : G) (hi : IsOpen (W i)) : IsOpen (sheet W b i a) := by
  refine open_iff.mpr fun j c ↦ isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
  have h : b j c =ᶠ[𝓝 y.val] b i a := Germ.coe_eq.mp hy.2
  have ht : Tendsto (Subtype.val : W j → Y) (𝓝 y) (𝓝 y.val) :=
    continuous_subtype_val.continuousAt
  filter_upwards [ht (hi.mem_nhds hy.1), ht.eventually h.eventuallyEq_nhds] with z hz he
  exact ⟨hz, Germ.coe_eq.mpr he⟩

theorem sheet_open_iff (i : I) (a : G) (hi : IsOpen (W i)) {V : Set Y} (hv : V ⊆ W i) :
    IsOpen V ↔ IsOpen (Point.base ⁻¹' V ∩ sheet W b i a) := by
  constructor
  · intro h
    have hpre : IsOpen ((Point.base : Point W b → Y) ⁻¹' V) :=
      open_iff.mpr fun _ _ ↦ h.preimage continuous_subtype_val
    exact hpre.inter (sheet_open i a hi)
  · intro h
    have ho := hi.isOpenMap_subtype_val _ (open_iff.mp h i a)
    have e : Subtype.val '' (sectionAt W b i a ⁻¹' (Point.base ⁻¹' V ∩ sheet W b i a)) = V := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy.1
      · intro hx
        exact ⟨⟨x, hv hx⟩, ⟨hx, hv hx, rfl⟩, rfl⟩
    exact e ▸ ho

theorem sheet_inj (i : I) (a : G) : InjOn Point.base (sheet W b i a) := by
  rintro ⟨x, p, hp⟩ hx ⟨y, q, hq⟩ hy he
  change x = y at he
  subst y
  have e : p = q := hx.2.trans hy.2.symm
  cases e
  rfl

/-- The charts supply an actual covering map. The two compatibility conditions concern
only comparisons of individual functions on a single chart or at one overlap point. -/
theorem covering [Nonempty G] (ho : ∀ i, IsOpen (W i)) (hc : ∀ y, ∃ i, y ∈ W i)
    (transfer : ∀ i j a y, y ∈ W i → y ∈ W j → ∃ c, b i a =ᶠ[𝓝 y] b j c)
    (rigid : ∀ i a c y, y ∈ W i → b i a =ᶠ[𝓝 y] b i c → EqOn (b i a) (b i c) (W i)) :
    IsCoveringMap (Point.base : Point W b → Y) := by
  classical
  intro x
  obtain ⟨i, hx⟩ := hc x
  let a₀ : G := Classical.arbitrary G
  let : Nonempty (Y → Point W b) := ⟨fun _ ↦ sectionAt W b i a₀ ⟨x, hx⟩⟩
  let restrict := fun a ↦ (W i).domRestrict (b i a)
  let J := ↥(range restrict)
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  let : Nonempty J := ⟨⟨restrict a₀, a₀, rfl⟩⟩
  have picked : ∀ j : J, ∃ a, restrict a = j.val := fun j ↦ j.property
  choose rep hrep using picked
  let S := fun j : J ↦ sheet W b i (rep j)
  have onto : ∀ j, SurjOn Point.base (S j) (W i) := fun j y hy ↦
    ⟨sectionAt W b i (rep j) ⟨y, hy⟩, ⟨hy, rfl⟩, rfl⟩
  have disj : Pairwise (fun j k ↦ Disjoint (S j) (S k)) := by
    intro j k hjk
    refine disjoint_left.mpr fun z hz hz' ↦ hjk ?_
    have he := rigid i (rep j) (rep k) z.base hz.1 (Germ.coe_eq.mp (hz.2.symm.trans hz'.2))
    apply Subtype.ext
    rw [← hrep j, ← hrep k]
    exact funext fun y ↦ he y.property
  have exhaustive : Point.base ⁻¹' W i ⊆ ⋃ j, S j := by
    intro z hz
    obtain ⟨l, a, hl, hza⟩ := z.represented
    obtain ⟨c, h⟩ := transfer l i a z.base hl hz
    let j : J := ⟨restrict c, c, rfl⟩
    refine mem_iUnion.mpr ⟨j, hz, hza.trans (Germ.coe_eq.mpr (h.trans ?_))⟩
    filter_upwards [(ho i).mem_nhds hz] with y hy
    exact (congrFun (hrep j) ⟨y, hy⟩).symm
  let t := IsOpen.trivializationDiscrete (f := Point.base) S (W i) (ho i)
    (fun j _ h ↦ sheet_open_iff i (rep j) (ho i) h)
    (fun j ↦ sheet_inj i (rep j)) onto disj exhaustive
  exact (IsEvenlyCovered.of_trivialization (t := t) hx).to_isEvenlyCovered_preimage

variable {X : Type*} [TopologicalSpace X]

private theorem map_comp_apply {A : Type*} [TopologicalSpace A] (g : C(Y, X)) (f : C(A, Y))
    (a : A) (γ : FundamentalGroup A a) :
    FundamentalGroup.map (g.comp f) a γ =
      FundamentalGroup.map g (f a) (FundamentalGroup.map f a γ) := by
  exact congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.map_comp (p := γ.toPath) (f := f) (g := g))

/-- A loop in the inverse image of a simply connected neighbourhood becomes trivial
in the whole resolution. Only injectivity at the chosen base point is used. -/
theorem inclusion_loop (π : C(Y, X)) (U : Set X) [SimplyConnectedSpace U]
    (x : ↥(π ⁻¹' U)) (hinj : Function.Injective (FundamentalGroup.map π x.val))
    (γ : FundamentalGroup ↥(π ⁻¹' U) x) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(π ⁻¹' U), Y)) x γ = 1 := by
  let incl : C(↥(π ⁻¹' U), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(↥(π ⁻¹' U), U) := ⟨U.restrictPreimage π, π.continuous.restrictPreimage⟩
  apply hinj
  rw [map_one]
  refine (map_comp_apply π incl x γ).symm.trans ?_
  change FundamentalGroup.map (j.comp r) x γ = 1
  rw [map_comp_apply, Subsingleton.elim (FundamentalGroup.map r x γ) 1, map_one]

/-- Continue a prescribed germ to the entire inverse image. Branch agreement holds in a
neighbourhood of each point, including those over the exceptional locus. -/
theorem continuation (ho : ∀ i, IsOpen (W i)) (cov : IsCoveringMap (Point.base : Point W b → Y))
    (π : C(Y, X)) (U : Set X) [SimplyConnectedSpace U]
    [PathConnectedSpace ↥(π ⁻¹' U)] [LocallyPathConnectedSpace ↥(π ⁻¹' U)]
    (x : ↥(π ⁻¹' U)) (hinj : Function.Injective (FundamentalGroup.map π x.val))
    (i : I) (a : G) (hx : x.val ∈ W i) :
    ∃ L : ↥(π ⁻¹' U) → D,
      (∀ᶠ z in 𝓝 x, L z = b i a z.val) ∧
      ∀ y, ∃ j c, ∀ᶠ z in 𝓝 y, z.val ∈ W j ∧ L z = b j c z.val := by
  let incl : C(↥(π ⁻¹' U), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let e := sectionAt W b i a ⟨x.val, hx⟩
  have he : e.base = incl x := rfl
  obtain ⟨F, ⟨hFx, hF⟩, _⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
    (f := incl) (a₀ := x) (e₀ := e) he (by
      rintro _ ⟨γ, rfl⟩
      rw [show FundamentalGroup.map incl x γ = 1 from inclusion_loop π U x hinj γ]
      exact Subgroup.one_mem _)
  let L := fun z ↦ (F z).germ.value
  have local_eq (y : ↥(π ⁻¹' U)) (j : I) (c : G) (hy : F y ∈ sheet W b j c) :
      ∀ᶠ z in 𝓝 y, z.val ∈ W j ∧ L z = b j c z.val := by
    filter_upwards [((sheet_open j c (ho j)).preimage F.continuous).mem_nhds hy] with z hz
    have hz' : F z ∈ sheet W b j c := hz
    have hbase : (F z).base = z.val := congrFun hF z
    rw [← hbase]
    exact ⟨hz'.1, congrArg Germ.value hz'.2⟩
  refine ⟨L, ?_, fun y ↦ ?_⟩
  · exact (local_eq x i a (by rw [hFx]; exact ⟨hx, rfl⟩)).mono fun _ h ↦ h.2
  · obtain ⟨j, c, h, h'⟩ := (F y).represented
    exact ⟨j, c, local_eq y j c ⟨h, h'⟩⟩

section Analytic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace D] [T2Space D]

/-- At a coincidence point, the two maps can be expressed in the same analytic
coordinates on source and target, after shrinking to a connected coordinate chart. -/
def CommonCoordinates (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f g : Y → D) (y : Y) : Prop :=
  ∃ (e : OpenPartialHomeomorph Y E) (d : OpenPartialHomeomorph D F),
    y ∈ e.source ∧ IsPreconnected e.target ∧
    MapsTo f e.source d.source ∧ MapsTo g e.source d.source ∧
    AnalyticOnNhd 𝕜 (d ∘ f ∘ e.symm) e.target ∧ AnalyticOnNhd 𝕜 (d ∘ g ∘ e.symm) e.target

/-- The identity theorem on an overlap. The source and the period domain need only
have local coordinates at coincidence points. -/
theorem identity_on_overlap {f g : Y → D} {V : Set Y} (ho : IsOpen V) (hc : IsPreconnected V)
    (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (ha : ∀ y ∈ V, f y = g y → CommonCoordinates 𝕜 E F f g y)
    {x : Y} (hx : x ∈ V) (h : f =ᶠ[𝓝 x] g) : EqOn f g V := by
  let A := {z | f =ᶠ[𝓝 z] g}
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ hz ↦
    Filter.EventuallyEq.eventuallyEq_nhds hz
  have sub : V ⊆ A := by
    refine hc.subset_of_closure_inter_subset hA ⟨x, hx, h⟩ ?_
    rintro y ⟨hy, hyV⟩
    have hyfg : f y = g y := tendsto_nhds_unique_of_frequently_eq
      (hf.continuousAt (ho.mem_nhds hyV)) (hg.continuousAt (ho.mem_nhds hyV))
      ((mem_closure_iff_frequently.mp hy).mono fun _ hz ↦
        (show f =ᶠ[𝓝 _] g from hz).self_of_nhds)
    obtain ⟨e, d, hy', he, hdf, hdg, haf, hag⟩ := ha y hyV hyfg
    obtain ⟨z, hz, hzA⟩ := mem_closure_iff.mp hy e.source e.open_source hy'
    have ht : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
      simpa only [e.left_inv hz] using (e.continuousAt_symm (e.map_source hz)).tendsto
    have eq := haf.eqOn_of_preconnected_of_eventuallyEq hag he (e.map_source hz)
      (show (d ∘ f ∘ e.symm) =ᶠ[𝓝 (e z)] (d ∘ g ∘ e.symm) from
        (ht.eventually (show ∀ᶠ t in 𝓝 z, f t = g t from hzA)).mono fun _ hfg ↦ congrArg d hfg)
    change f =ᶠ[𝓝 y] g
    filter_upwards [e.open_source.mem_nhds hy'] with w hw
    apply d.injOn (hdf hw) (hdg hw)
    simpa only [Function.comp_apply, e.left_inv hw] using eq (e.map_source hw)
  exact fun z hz ↦ (show f =ᶠ[𝓝 z] g from sub hz).self_of_nhds

variable [ChartedSpace E Y] [ChartedSpace F D] [LocallyConnectedSpace E]

omit [T2Space D] in
/-- Analyticity in the preferred charts supplies a common coordinate neighbourhood
at any coincidence, without requiring a global vector-space chart for the domain. -/
theorem commonCoordinates_of_contMDiffAt {f g : Y → D} {y : Y}
    (hf : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) ω f y)
    (hg : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) ω g y) (heq : f y = g y) :
    CommonCoordinates 𝕜 E F f g y := by
  let e := chartAt E y
  let d := chartAt F (f y)
  have hy : y ∈ e.source := mem_chart_source E y
  have hd : f y ∈ d.source := mem_chart_source F (f y)
  have cd (k : Y → D) (hk : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) ω k y) (hk' : k y = f y) :
      ContDiffAt 𝕜 ω (d ∘ k ∘ e.symm) (e y) := by
    have h := (contMDiffAt_iff.mp hk).2
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, hk'] at h
    exact h
  have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hy] using (e.continuousAt_symm (e.map_source hy)).tendsto
  have hmf := ht (hf.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hd))
  have hmg := ht (hg.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds (heq ▸ hd)))
  obtain ⟨V, ⟨hV, hyV, hc⟩, hsub⟩ := (LocallyConnectedSpace.open_connected_basis (e y)).mem_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hy)) (inter_mem hmf (inter_mem hmg
      (inter_mem ((cd f hf rfl).eventually (by simp)) ((cd g hg heq.symm).eventually (by simp))))))
  let a := (e.symm.restrOpen V hV).symm
  have hsrc : ∀ z ∈ a.source, f z ∈ d.source ∧ g z ∈ d.source := by
    intro z hz
    have h := hsub (a.map_source hz).2
    have he : e.symm (e z) = z := e.left_inv hz.1
    exact ⟨he ▸ (show f (e.symm (e z)) ∈ d.source from h.2.1),
      he ▸ (show g (e.symm (e z)) ∈ d.source from h.2.2.1)⟩
  refine ⟨a, d, ⟨hy, hyV⟩, ?_, fun z hz ↦ (hsrc z hz).1, fun z hz ↦ (hsrc z hz).2,
    fun _ hz ↦ (hsub hz.2).2.2.2.1.analyticAt, fun _ hz ↦ (hsub hz.2).2.2.2.2.analyticAt⟩
  change IsPreconnected (e.target ∩ V)
  rw [inter_eq_self_of_subset_right (show V ⊆ e.target from fun _ h ↦ (hsub h).1)]
  exact hc.isPreconnected

/-- The identity theorem for maps between analytic manifolds, in terms of germs. -/
theorem analytic_germ_eqOn {f g : Y → D} {V : Set Y} (ho : IsOpen V) (hc : IsPreconnected V)
    (hf : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω f V) (hg : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω g V)
    {x : Y} (hx : x ∈ V) (heq : f =ᶠ[𝓝 x] g) : EqOn f g V :=
  identity_on_overlap ho hc hf.continuousOn hg.continuousOn (fun _ hy ↦
    commonCoordinates_of_contMDiffAt (hf.contMDiffAt (ho.mem_nhds hy))
      (hg.contMDiffAt (ho.mem_nhds hy))) hx heq

/-- A countable family of analytic maps matching a fixed map pointwise on a connected
open set contains one member matching the map on that entire set. -/
theorem analytic_translate [BaireSpace Y] [Countable G] {V : Set Y} (hV : IsOpen V)
    (hc : IsConnected V) {f : Y → D} {g : G → Y → D}
    (hf : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω f V)
    (hg : ∀ a, ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (g a) V)
    (pointwise : ∀ z ∈ V, ∃ a, f z = g a z) : ∃ a, EqOn f (g a) V := by
  let : BaireSpace V := hV.baireSpace
  let : Nonempty V := hc.nonempty.to_subtype
  suffices ∃ a, V.domRestrict f = V.domRestrict (g a) by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, fun y hy ↦ congrFun ha ⟨y, hy⟩⟩
  refine exists_chart_translate (V.domRestrict f) (fun a ↦ V.domRestrict (g a))
    (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn)
    (fun a ↦ continuousOn_iff_continuous_domRestrict.mp (hg a).continuousOn)
    (fun y ↦ pointwise y y.property) ?_
  rintro a ⟨z, hz⟩
  funext y
  refine analytic_germ_eqOn hV hc.isPreconnected hf (hg a) z.property ?_ y.property
  have hopen := hV.isOpenMap_subtype_val _ (isOpen_interior (s := {w : V | f w = g a w}))
  filter_upwards [hopen.mem_nhds ⟨z, hz, rfl⟩] with w hw
  obtain ⟨t, ht, rfl⟩ := hw
  exact (show interior {w : V | f w = g a w} ⊆ {w : V | f w = g a w} from interior_subset) ht

/-- Analyticity and pointwise orbit matching give the covering, including where the
stabilizer is nontrivial. No transition functions or continuation data are assumed. -/
theorem analytic_covering [LocallyConnectedSpace Y] [BaireSpace Y] [Countable G] [Nonempty G]
    (ho : ∀ i, IsOpen (W i)) (hc : ∀ i, IsPreconnected (W i)) (cover : ∀ y, ∃ i, y ∈ W i)
    (hb : ∀ i a, ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (b i a) (W i))
    (pointwise : ∀ i j a y, y ∈ W i → y ∈ W j → ∃ c, b i a y = b j c y) :
    IsCoveringMap (Point.base : Point W b → Y) := by
  refine covering ho cover ?_ (fun i a c _ hy h ↦
    analytic_germ_eqOn (ho i) (hc i) (hb i a) (hb i c) hy h)
  intro i j a y hi hj
  obtain ⟨V, ⟨hV, hyV, hVc⟩, hsub⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
    (((ho i).inter (ho j)).mem_nhds ⟨hi, hj⟩)
  obtain ⟨c, he⟩ := analytic_translate hV hVc
    ((hb i a).mono fun _ h ↦ (hsub h).1) (fun c ↦ (hb j c).mono fun _ h ↦ (hsub h).2)
    (fun z hz ↦ pointwise i j a z (hsub hz).1 (hsub hz).2)
  refine ⟨c, ?_⟩
  filter_upwards [hV.mem_nhds hyV] with z hz
  exact he hz

/-- The single-valued analytic lift on the resolution. Its values outside the inverse
image are immaterial. In particular there is no finiteness condition on the period map. -/
theorem analytic_continuation [LocallyPathConnectedSpace Y] [BaireSpace Y]
    [Countable G] [Nonempty G] {P : Type*} (π : C(Y, X)) (U : Set X)
    [SimplyConnectedSpace U] (hU : IsOpen U) (hconn : IsConnected (π ⁻¹' U))
    (period : X → P) (q : D → P)
    (ho : ∀ i, IsOpen (W i)) (cover : ∀ y, ∃ i, y ∈ W i)
    (hb : ∀ i a, ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (b i a) (W i))
    (orbit : ∀ i y, y ∈ W i → ∀ d, q d = period (π y) ↔ ∃ a, d = b i a y)
    (x : ↥(π ⁻¹' U)) (hinj : Function.Injective (FundamentalGroup.map π x.val))
    (i : I) (a : G) (hx : x.val ∈ W i) :
    ∃ L : Y → D, ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω L (π ⁻¹' U) ∧
      (∀ y ∈ π ⁻¹' U, q (L y) = period (π y)) ∧ L =ᶠ[𝓝 x.val] b i a ∧
      ∀ y ∈ π ⁻¹' U, ∃ j c, y ∈ W j ∧ L =ᶠ[𝓝 y] b j c := by
  have hopen := hU.preimage π.continuous
  let : ConnectedSpace ↥(π ⁻¹' U) := isConnected_iff_connectedSpace.mp hconn
  let : LocallyPathConnectedSpace ↥(π ⁻¹' U) := hopen.locallyPathConnectedSpace
  let : PathConnectedSpace ↥(π ⁻¹' U) := PathConnectedSpace.of_locallyPathConnectedSpace
  -- A chart pulled back to a common resolution can be disconnected. Refine at
  -- every marked point so the chosen chart and germ survive the refinement.
  let J := Σ j, ↥(W j)
  have neighbourhood : ∀ t : J, ∃ V : Set Y,
      (IsOpen V ∧ t.2.val ∈ V ∧ IsConnected V) ∧ V ⊆ W t.1 := fun t ↦
    (LocallyConnectedSpace.open_connected_basis t.2.val).mem_iff.mp
      ((ho t.1).mem_nhds t.2.property)
  choose V hv hs using neighbourhood
  have hvo : ∀ t, IsOpen (V t) := fun t ↦ (hv t).1
  have hvc : ∀ t, IsPreconnected (V t) := fun t ↦ (hv t).2.2.isPreconnected
  have hcover : ∀ y, ∃ t, y ∈ V t := by
    intro y
    obtain ⟨j, hj⟩ := cover y
    exact ⟨⟨j, y, hj⟩, (hv ⟨j, y, hj⟩).2.1⟩
  have cov := analytic_covering (b := fun t : J ↦ b t.1) hvo hvc hcover
    (fun t c ↦ (hb t.1 c).mono (hs t)) (fun j k c y hj hk ↦
      (orbit k.1 y (hs k hk) _).mp ((orbit j.1 y (hs j hj) _).mpr ⟨c, rfl⟩))
  let t₀ : J := ⟨i, x.val, hx⟩
  obtain ⟨l, hlx, hl⟩ := continuation hvo cov π U x hinj t₀ a (hv t₀).2.1
  let L := Function.extend Subtype.val l (b i a)
  have agree (z : ↥(π ⁻¹' U)) (f : Y → D) (he : ∀ᶠ w in 𝓝 z, l w = f w.val) :
      L =ᶠ[𝓝 z.val] f := by
    apply (hopen.isOpenMap_subtype_val.nhds_le z)
    change ∀ᶠ w in 𝓝 z, L w.val = f w.val
    filter_upwards [he] with w hw
    exact (Subtype.val_injective.extend_apply l (b i a) w).trans hw
  have charts : ∀ y ∈ π ⁻¹' U, ∃ j c, y ∈ W j ∧ L =ᶠ[𝓝 y] b j c := by
    intro y hy
    obtain ⟨j, c, h⟩ := hl ⟨y, hy⟩
    exact ⟨j.1, c, hs j h.self_of_nhds.1, agree ⟨y, hy⟩ _ (h.mono fun _ hw ↦ hw.2)⟩
  refine ⟨L, ?_, ?_, agree x _ hlx, charts⟩
  · intro y hy
    obtain ⟨j, c, hj, he⟩ := charts y hy
    exact (((hb j c).contMDiffAt ((ho j).mem_nhds hj)).congr_of_eventuallyEq he).contMDiffWithinAt
  · intro y hy
    obtain ⟨j, c, hj, he⟩ := charts y hy
    exact (orbit j y hj _).mpr ⟨c, he.self_of_nhds⟩

end Analytic

/-- Restriction of the resolution to an open neighbourhood preserves connected fibres. -/
theorem connected_restrict_fibre (π : C(Y, X)) {U : Set X} (hU : IsOpen U)
    (hfib : ∀ x ∈ U, IsConnected (π ⁻¹' {x})) (x : U) :
    IsConnected (U.restrictPreimage π ⁻¹' {x}) := by
  have h := (hfib x.val x.property).preimage_of_isOpenMap Subtype.val_injective
    (hU.preimage π.continuous).isOpenMap_subtype_val (by
      intro y hy
      change π y = x.val at hy
      exact ⟨⟨y, show π y ∈ U from hy.symm ▸ x.property⟩, rfl⟩)
  have eq : U.restrictPreimage π ⁻¹' {x} =
      (Subtype.val : ↥(π ⁻¹' U) → Y) ⁻¹' (π ⁻¹' {x.val}) := by
    ext z
    exact Subtype.ext_iff
  exact eq.symm ▸ h

/-- A countable orbit forces the continuation to be constant on every fibre. We use
only complete regularity and Hausdorff separation of the target. -/
theorem factor_through_orbits [TopologicalSpace D] [T35Space D] {P : Type*}
    (r : C(Y, X)) (l : C(Y, D)) (q : D → P) (period : X → P)
    (hfib : ∀ x, IsConnected (r ⁻¹' {x})) (hq : ∀ y, q (l y) = period (r y))
    (horbit : ∀ y, (q ⁻¹' {q (l y)}).Countable) : Function.FactorsThrough l r := by
  intro y z he
  have him := (hfib (r y)).isPreconnected.image l l.continuous.continuousOn
  have hsub : l '' (r ⁻¹' {r y}) ⊆ q ⁻¹' {q (l y)} := by
    rintro _ ⟨w, hw, rfl⟩
    change r w = r y at hw
    change q (l w) = q (l y)
    rw [hq, hw, hq]
  by_contra hne
  obtain ⟨u, hu, hdiff⟩ := separatesPoints_continuous_of_t35Space hne
  apply hdiff
  exact countableConnectedImage him (show Continuous u from hu) (((horbit y).mono hsub).image u)
    ⟨l y, ⟨y, rfl, rfl⟩, rfl⟩ ⟨l z, ⟨z, he.symm, rfl⟩, rfl⟩

end LiftGerm

section Horizontal


variable {𝕜 E F Y D : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace Y] [TopologicalSpace D] [ChartedSpace E Y] [ChartedSpace F D]

private theorem tangentMap_of_germ {f g : Y → D} (v : TangentBundle 𝓘(𝕜, E) Y)
    (h : f =ᶠ[𝓝 v.proj] g) :
    tangentMap 𝓘(𝕜, E) 𝓘(𝕜, F) f v = tangentMap 𝓘(𝕜, E) 𝓘(𝕜, F) g v := by
  have hs : {y | f y = g y} ∈ 𝓝 v.proj := h
  have he := tangentMapWithin_congr (I := 𝓘(𝕜, E)) (I' := 𝓘(𝕜, F)) (f := f) (f₁ := g)
    (s := {y | f y = g y}) (fun _ hy ↦ hy) v (mem_of_mem_nhds hs)
  unfold tangentMapWithin at he
  rw [mfderivWithin_of_mem_nhds hs, mfderivWithin_of_mem_nhds hs] at he
  exact he

/-- On the dense isomorphism locus of a modification the local inverse supplies
all the tangent lifts needed in the horizontality argument. -/
theorem generic_surjectivity_of_local_sections
    (π : Y → D) (hπ : MDifferentiable 𝓘(𝕜, E) 𝓘(𝕜, F) π) {U : Set D}
    (h : U ⊆ closure {x ∈ U | ∃ s : D → Y, MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, E) s x ∧
      π ∘ s =ᶠ[𝓝 x] id}) :
    U ⊆ closure {x ∈ U | ∃ y, π y = x ∧ Function.Surjective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) π y)} := by
  refine h.trans (closure_mono ?_)
  rintro x ⟨hx, s, hs, he⟩
  refine ⟨hx, s x, he.self_of_nhds, fun v ↦ ⟨mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) s x v, ?_⟩⟩
  have hv := tangentMap_of_germ (𝕜 := 𝕜) (E := F) (F := F) ⟨x, v⟩ he
  rw [tangentMap_comp_at _ (hπ _) hs, tangentMap_id] at hv
  exact congrArg (fun p : TangentBundle 𝓘(𝕜, F) D ↦ (p.2 : F)) hv

/-- Horizontality on a smooth test space, in particular on the fixed resolution.
`H` is the closed set of horizontal tangent vectors in the period domain. The germ
comparison from `transfer_period_via_common_resolution` suffices to pull the
horizontal equations back to `Y`. Surjectivity of the differential is needed at
just one preimage above each point of a dense subset of `U`. -/
theorem horizontal_descent_of_local_translates
    {M X Z B I G : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [TopologicalSpace X] [TopologicalSpace Z]
    [ChartedSpace M X] [ChartedSpace B Z] [IsManifold 𝓘(𝕜, M) 1 X]
    [IsManifold 𝓘(𝕜, F) 1 D] [SMul G D]
    (π : Y → X) (σ : Y → Z) (hπ : MDifferentiable 𝓘(𝕜, E) 𝓘(𝕜, M) π)
    (hσ : MDifferentiable 𝓘(𝕜, E) 𝓘(𝕜, B) σ) {U : Set X} (hU : IsOpen U)
    (hd : U ⊆ closure {x ∈ U | ∃ y, π y = x ∧ Function.Surjective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, M) π y)})
    (H : Set (TangentBundle 𝓘(𝕜, F) D)) (hH : IsClosed H)
    (ha : ∀ a : G, MDifferentiable 𝓘(𝕜, F) 𝓘(𝕜, F) (fun d : D ↦ a • d))
    (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(𝕜, F) 𝓘(𝕜, F) (fun d : D ↦ a • d)) H H)
    (W : I → Set Z) (f : I → Z → D)
    (hf : ∀ j z, z ∈ W j → MDifferentiableAt 𝓘(𝕜, B) 𝓘(𝕜, F) (f j) z)
    (hhor : ∀ j (v : TangentBundle 𝓘(𝕜, B) Z), v.proj ∈ W j →
      tangentMap 𝓘(𝕜, B) 𝓘(𝕜, F) (f j) v ∈ H)
    {g : X → D} (hg : ContMDiffOn 𝓘(𝕜, M) 𝓘(𝕜, F) ω g U)
    (hlocal : ∀ y ∈ π ⁻¹' U, ∃ j, ∃ a : G, σ y ∈ W j ∧ g ∘ π =ᶠ[𝓝 y] (fun z ↦ a • f j (σ z))) :
    ∀ v : TangentBundle 𝓘(𝕜, M) X, v.proj ∈ U → tangentMap 𝓘(𝕜, M) 𝓘(𝕜, F) g v ∈ H := by
  have above (u : TangentBundle 𝓘(𝕜, E) Y) (hu : π u.proj ∈ U) :
      tangentMap 𝓘(𝕜, E) 𝓘(𝕜, F) (g ∘ π) u ∈ H := by
    obtain ⟨j, a, hj, he⟩ := hlocal u.proj hu
    rw [tangentMap_of_germ (F := F) u he]
    change tangentMap 𝓘(𝕜, E) 𝓘(𝕜, F) ((fun d : D ↦ a • d) ∘ f j ∘ σ) u ∈ H
    have hfj := hf j (σ u.proj) hj
    rw [tangentMap_comp_at u (ha a _) (hfj.comp _ (hσ _))]
    apply hinv a
    rw [tangentMap_comp_at u hfj (hσ _)]
    exact hhor j _ hj
  let S := {x ∈ U | ∃ y, π y = x ∧ Function.Surjective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, M) π y)}
  have onS : ∀ v : TangentBundle 𝓘(𝕜, M) X, v.proj ∈ S →
      tangentMap 𝓘(𝕜, M) 𝓘(𝕜, F) g v ∈ H := by
    rintro ⟨x, v⟩ ⟨hx, y, hy, hdy⟩
    change π y = x at hy
    subst x
    obtain ⟨w, rfl⟩ := hdy v
    have hp := above ⟨y, w⟩ hx
    have hgy := (hg.contMDiffAt (hU.mem_nhds (show π y ∈ U from hx))).mdifferentiableAt (by simp)
    rw [tangentMap_comp_at _ hgy (hπ y)] at hp
    exact hp
  let pr : TangentBundle 𝓘(𝕜, M) X → X := fun v ↦ v.proj
  have hop : IsOpenMap pr := FiberBundle.isOpenMap_proj M (TangentSpace 𝓘(𝕜, M) (M := X))
  have hc : ContinuousOn (tangentMap 𝓘(𝕜, M) 𝓘(𝕜, F) g) (pr ⁻¹' U) := by
    apply (hg.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr
    intro v hv
    unfold tangentMapWithin tangentMap
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds (show v.proj ∈ U from hv))]
  intro v hv
  have hvS : v ∈ closure (pr ⁻¹' S) := hop.preimage_closure_subset_closure_preimage (hd hv)
  have hpr : Continuous pr := FiberBundle.continuous_proj M (TangentSpace 𝓘(𝕜, M) (M := X))
  exact hH.mem_of_frequently_of_tendsto ((mem_closure_iff_frequently.mp hvS).mono onS)
    (hc.continuousAt ((hU.preimage hpr).mem_nhds hv))

end Horizontal

open LiftGerm

variable {𝕜 E F X Y D P I G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D] [T35Space D]
  [ChartedSpace E Y] [ChartedSpace F D] [LocallyConnectedSpace E]
  [LocallyPathConnectedSpace Y] [BaireSpace Y] [Group G] [Countable G] [MulAction G D]

/-- Theorem 6.1, descent of a given period germ. The input is a family of analytic
lifts on the resolution and an analytic action describing equality in the orbit space.
Neither a single-valued lift nor an action on germs, nor simple connectivity of the
inverse image is needed. Uniqueness is relative to the specified initial germ.

The finiteness conclusion is local to any locus `V` on which the period has finite
fibres. One can use `V = univ` on the original atlas or just the isomorphism locus on
a functorial resolution. No finiteness is used to perform the descent itself. -/
theorem descend_period_from_local_charts
    (π : C(Y, X)) (U : Set X) [SimplyConnectedSpace U] (hU : IsOpen U)
    (hclosed : IsClosedMap π) (hfib : ∀ x ∈ U, IsConnected (π ⁻¹' {x}))
    (period : X → P) (q : D → P) (horbit : ∀ d e, q d = q e ↔ ∃ a : G, d = a • e)
    (ha : ∀ a : G, ContMDiff 𝓘(𝕜, F) 𝓘(𝕜, F) ω (fun d : D ↦ a • d))
    (W : I → Set Y) (f : I → Y → D) (ho : ∀ i, IsOpen (W i))
    (cover : ∀ y, ∃ i, y ∈ W i)
    (hf : ∀ i, ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (f i) (W i))
    (hq : ∀ i y, y ∈ W i → q (f i y) = period (π y))
    (x : ↥(π ⁻¹' U)) (hinj : Function.Injective (FundamentalGroup.map π x.val))
    (i : I) (hx : x.val ∈ W i) :
    ∃! g : U → D, Continuous g ∧ (∀ t, q (g t) = period t.val) ∧
      (∀ V : Set X, (∀ p, (V ∩ period ⁻¹' {p}).Finite) →
        ∀ d, (Subtype.val ⁻¹' V ∩ g ⁻¹' {d}).Finite) ∧
      ∃ L : Y → D, (∀ z : ↥(π ⁻¹' U), g (U.restrictPreimage π z) = L z.val) ∧
        ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω L (π ⁻¹' U) ∧ L =ᶠ[𝓝 x.val] f i ∧
        ∀ y ∈ π ⁻¹' U, ∃ j, ∃ a : G, y ∈ W j ∧ L =ᶠ[𝓝 y] (fun z ↦ a • f j z) := by
  let r : C(↥(π ⁻¹' U), U) := ⟨U.restrictPreimage π, π.continuous.restrictPreimage⟩
  have hr : ∀ t, IsConnected (r ⁻¹' {t}) := connected_restrict_fibre π hU hfib
  have quotient : IsQuotientMap r := (hclosed.restrictPreimage U).isQuotientMap r.continuous
    (fun t ↦ (hr t).nonempty)
  have hconn := connected_resolution_preimage π U hclosed
    (isConnected_iff_connectedSpace.mpr inferInstance) hfib
  let b := fun i (a : G) (y : Y) ↦ a • f i y
  have hb : ∀ j c, ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (b j c) (W j) := fun j c ↦
    (ha c).comp_contMDiffOn (hf j)
  have orbit : ∀ j y, y ∈ W j → ∀ d, q d = period (π y) ↔ ∃ c, d = b j c y := by
    intro j y hj d
    rw [← hq j y hj]
    exact horbit _ _
  obtain ⟨L, hL, hLq, hLx, hLloc⟩ := analytic_continuation π U hU hconn period q
    ho cover hb orbit x hinj i 1 hx
  have init : L =ᶠ[𝓝 x.val] f i := hLx.mono fun z hz ↦ hz.trans (one_smul G (f i z))
  let l : C(↥(π ⁻¹' U), D) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hL.continuousOn⟩
  have hlq : ∀ z, q (l z) = period (r z).val := fun z ↦ hLq z.val z.property
  have factor : Function.FactorsThrough l r := by
    refine factor_through_orbits r l q (fun t ↦ period t.val) hr hlq (fun z ↦ ?_)
    apply (countable_range (fun a : G ↦ a • l z)).mono
    intro d hd
    obtain ⟨a, he⟩ := (horbit d (l z)).mp hd
    exact ⟨a, he.symm⟩
  let g := quotient.lift l factor
  have hg : ∀ z, g (r z) = L z.val := fun z ↦ DFunLike.congr_fun (quotient.lift_comp l factor) z
  have hgq : ∀ t, q (g t) = period t.val := by
    intro t
    obtain ⟨z, rfl⟩ := quotient.surjective t
    rw [hg]
    exact hLq z.val z.property
  refine ⟨g, ⟨g.continuous, hgq, ?_, L, hg, hL, init, hLloc⟩, ?_⟩
  · intro V hfin d
    apply Set.Finite.of_injOn (f := Subtype.val) _ Subtype.val_injective.injOn (hfin (q d))
    rintro t ⟨ht, hd⟩
    exact ⟨ht, (hgq t).symm.trans (congrArg q (show g t = d from hd))⟩
  · rintro k ⟨_, _, _, M, hk, hM, hMx, _⟩
    have eq := analytic_germ_eqOn (hU.preimage π.continuous) hconn.isPreconnected hM hL
      x.property (hMx.trans init.symm)
    funext t
    obtain ⟨z, rfl⟩ := quotient.surjective t
    exact (hk z).trans ((eq z.property).trans (hg z).symm)

omit [T35Space D] [LocallyConnectedSpace E] [LocallyPathConnectedSpace Y] [BaireSpace Y] in
/-- On a smooth target of the resolution, the scalar pushforward property suffices
for analytic descent into any finite dimensional analytic manifold. Restrict to
one target chart at a time. The descended scalar functions agree with the
coordinates of the given continuous descent by surjectivity alone. -/
theorem analytic_descent_of_scalar_pushforward
    {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M] [ChartedSpace M X]
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [IsManifold 𝓘(𝕜, F) ω D]
    (π : Y → X) {U : Set X} (hU : IsOpen U) (hsurj : ∀ x ∈ U, ∃ y, π y = x)
    (push : ∀ V : Set X, IsOpen V → V ⊆ U → ∀ u : Y → 𝕜,
      ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, 𝕜) ω u (π ⁻¹' V) → ∃ v : X → 𝕜,
        ContMDiffOn 𝓘(𝕜, M) 𝓘(𝕜, 𝕜) ω v V ∧ EqOn (v ∘ π) u (π ⁻¹' V))
    {g : X → D} (hc : ContinuousOn g U)
    (hl : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (g ∘ π) (π ⁻¹' U)) :
    ContMDiffOn 𝓘(𝕜, M) 𝓘(𝕜, F) ω g U := by
  intro x hx
  let d := chartAt F (g x)
  let V := U ∩ g ⁻¹' d.source
  have hV : IsOpen V := hc.isOpen_inter_preimage hU d.open_source
  have hxV : x ∈ V := ⟨hx, mem_chart_source F (g x)⟩
  have hd : ContMDiffOn 𝓘(𝕜, F) 𝓘(𝕜, F) ω d d.source := contMDiffOn_chart
  have hup : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (d ∘ g ∘ π) (π ⁻¹' V) :=
    hd.comp (hl.mono (preimage_mono inter_subset_left)) (fun _ hy ↦ hy.2)
  have scalar (ℓ : F →L[𝕜] 𝕜) : ContMDiffOn 𝓘(𝕜, M) 𝓘(𝕜, 𝕜) ω (ℓ ∘ d ∘ g) V := by
    obtain ⟨v, hv, hvu⟩ := push V hV inter_subset_left _ (ℓ.contMDiff.comp_contMDiffOn hup)
    apply hv.congr
    intro z hz
    obtain ⟨y, rfl⟩ := hsurj z hz.1
    exact (hvu (show y ∈ π ⁻¹' V from hz)).symm
  apply ContMDiffAt.contMDiffWithinAt
  refine contMDiffAt_iff.mpr ⟨hc.continuousAt (hU.mem_nhds hx), ?_⟩
  let A := (Module.finBasis 𝕜 F).equivFunL
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
    ← A.comp_contDiffAt_iff, contDiffAt_pi]
  intro k
  let ℓ : F →L[𝕜] 𝕜 := (ContinuousLinearMap.proj k).comp A.toContinuousLinearMap
  have h := (contMDiffAt_iff.mp ((scalar ℓ).contMDiffAt (hV.mem_nhds hxV))).2
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  exact h

/-- Transfer through a common resolution in the isolated singularity case of §6.
Here `Z` carries the original charts, `Y` dominates both `Z` and the fixed resolution
`X`, and `T` is the original atlas. The scalar pushforward hypothesis is used only
for the analyticity on `X`. The period need only have finite fibres on `T`.
After any further pullback `m` the conclusion controls fibres on every locus where
the composite map back to `T` is injective, even if it contracts exceptional fibres
elsewhere. A dense locus of differentiable local sections suffices for the resulting
lift to preserve any invariant closed horizontal distribution respected by the
original charts. The existence of the square remains a geometric input. -/
theorem transfer_period_via_common_resolution
    {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M] [ChartedSpace M X]
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [IsManifold 𝓘(𝕜, F) ω D]
    [IsManifold 𝓘(𝕜, M) 1 X]
    {T Z H : Type*} [TopologicalSpace Z] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [ChartedSpace H Z] (π : C(Y, X)) (σ : Y → Z) (ρ : X → T) (p : Z → T)
    (square : ∀ y, p (σ y) = ρ (π y)) (hσ : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, H) ω σ)
    (U : Set X) [SimplyConnectedSpace U] (hU : IsOpen U)
    (hclosed : IsClosedMap π) (hfib : ∀ x ∈ U, IsConnected (π ⁻¹' {x}))
    (push : ∀ V : Set X, IsOpen V → V ⊆ U → ∀ u : Y → 𝕜,
      ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, 𝕜) ω u (π ⁻¹' V) → ∃ v : X → 𝕜,
        ContMDiffOn 𝓘(𝕜, M) 𝓘(𝕜, 𝕜) ω v V ∧ EqOn (v ∘ π) u (π ⁻¹' V))
    (period : T → P) (hperiod : ∀ t, (period ⁻¹' {t}).Finite) (q : D → P)
    (horbit : ∀ d e, q d = q e ↔ ∃ a : G, d = a • e)
    (ha : ∀ a : G, ContMDiff 𝓘(𝕜, F) 𝓘(𝕜, F) ω (fun d : D ↦ a • d))
    (W : I → Set Z) (f : I → Z → D) (ho : ∀ i, IsOpen (W i)) (cover : ∀ z, ∃ i, z ∈ W i)
    (hf : ∀ i, ContMDiffOn 𝓘(𝕜, H) 𝓘(𝕜, F) ω (f i) (W i))
    (hq : ∀ i z, z ∈ W i → q (f i z) = period (p z))
    (x : ↥(π ⁻¹' U)) (hinj : Function.Injective (FundamentalGroup.map π x.val))
    (i : I) (hx : σ x.val ∈ W i) :
    ∃ g : X → D, ContMDiffOn 𝓘(𝕜, M) 𝓘(𝕜, F) ω g U ∧
      (∀ t ∈ U, q (g t) = period (ρ t)) ∧
      (∀ {N : Type*} (m : N → X) (V : Set N), MapsTo m V U → InjOn (ρ ∘ m) V →
        ∀ d, (V ∩ (g ∘ m) ⁻¹' {d}).Finite) ∧
      ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (g ∘ π) (π ⁻¹' U) ∧
      g ∘ π =ᶠ[𝓝 x.val] (f i ∘ σ) ∧
      (∀ y ∈ π ⁻¹' U, ∃ j, ∃ a : G, σ y ∈ W j ∧ g ∘ π =ᶠ[𝓝 y] (fun z ↦ a • f j (σ z))) ∧
      (MDifferentiable 𝓘(𝕜, E) 𝓘(𝕜, M) π →
        U ⊆ closure {t ∈ U | ∃ s : X → Y, MDifferentiableAt 𝓘(𝕜, M) 𝓘(𝕜, E) s t ∧
          π ∘ s =ᶠ[𝓝 t] id} →
        ∀ K : Set (TangentBundle 𝓘(𝕜, F) D), IsClosed K →
        (∀ a : G, MapsTo (tangentMap 𝓘(𝕜, F) 𝓘(𝕜, F) (fun d : D ↦ a • d)) K K) →
        (∀ j (v : TangentBundle 𝓘(𝕜, H) Z), v.proj ∈ W j →
          tangentMap 𝓘(𝕜, H) 𝓘(𝕜, F) (f j) v ∈ K) →
        ∀ v : TangentBundle 𝓘(𝕜, M) X, v.proj ∈ U → tangentMap 𝓘(𝕜, M) 𝓘(𝕜, F) g v ∈ K) := by
  have hcharts : ∀ j, ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (f j ∘ σ) (σ ⁻¹' W j) :=
    fun j ↦ (hf j).comp hσ.contMDiffOn (fun _ h ↦ h)
  obtain ⟨l, ⟨hl, hlq, _, L, he, hL, hLx, hLoc⟩, _⟩ :=
    descend_period_from_local_charts π U hU hclosed hfib
      (period ∘ ρ) q horbit ha (fun j ↦ σ ⁻¹' W j) (fun j ↦ f j ∘ σ)
      (fun j ↦ (ho j).preimage hσ.continuous) (fun y ↦ cover (σ y)) hcharts
      (fun j y hy ↦ (hq j (σ y) hy).trans (congrArg period (square y))) x hinj i hx
  let g := Function.extend Subtype.val l (fun _ ↦ L x.val)
  have hext (t : U) : g t.val = l t := Subtype.val_injective.extend_apply l _ t
  have hc : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.mpr
    (show Continuous (U.domRestrict g) from (show U.domRestrict g = l from funext hext).symm ▸ hl)
  have hgq : ∀ t ∈ U, q (g t) = period (ρ t) := fun t ht ↦
    (congrArg q (hext ⟨t, ht⟩)).trans (hlq ⟨t, ht⟩)
  have hgl : EqOn (g ∘ π) L (π ⁻¹' U) := fun y hy ↦ (hext ⟨π y, hy⟩).trans (he ⟨y, hy⟩)
  have germ (y : Y) (hy : y ∈ π ⁻¹' U) : g ∘ π =ᶠ[𝓝 y] L :=
    ((hU.preimage π.continuous).eventually_mem hy).mono fun _ h ↦ hgl h
  have hup : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) ω (g ∘ π) (π ⁻¹' U) :=
    hL.congr (fun _ hy ↦ hgl hy)
  have hg := analytic_descent_of_scalar_pushforward π hU (fun t ht ↦ (hfib t ht).nonempty)
    push hc hup
  have local_eq : ∀ y ∈ π ⁻¹' U, ∃ j, ∃ a : G, σ y ∈ W j ∧
      g ∘ π =ᶠ[𝓝 y] (fun z ↦ a • f j (σ z)) := by
    intro y hy
    obtain ⟨j, a, hj, h⟩ := hLoc y hy
    exact ⟨j, a, hj, (germ y hy).trans h⟩
  refine ⟨g, hg, hgq, ?_, hup, (germ _ x.property).trans hLx, local_eq, ?_⟩
  · intro N m V hm hV d
    exact finite_lift_fibres_on (ρ ∘ m) V period q (g ∘ m) hV hperiod
      (fun z hz ↦ hgq (m z) (hm hz)) d
  · intro hπ hsections K hK hinv hhor
    exact horizontal_descent_of_local_translates π σ hπ (hσ.mdifferentiable (by simp)) hU
      (generic_surjectivity_of_local_sections π hπ hsections) K hK
      (fun a ↦ (ha a).mdifferentiable (by simp)) hinv W f
      (fun j _ hj ↦ ((hf j).contMDiffAt ((ho j).mem_nhds hj)).mdifferentiableAt (by simp))
      hhor hg local_eq

end Q478.Res
