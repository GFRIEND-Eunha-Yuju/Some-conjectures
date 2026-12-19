import Q478.ResolutionLift
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Theorem 6.1: shrinking around exceptional fibres

For the loop argument in §6 one needs the map on fundamental groups induced by an
inclusion to vanish. We work in a prescribed open neighbourhood of the fibre. The
auxiliary space below remembers the endpoint and the relative homotopy class of a
path from a fixed point. A section over a compact set can be thickened by local
injectivity and compactness, even when there is no given neighbourhood retraction.
-/

open Set Filter Topology
open scoped unitInterval

namespace Q478.Res

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

namespace Endpoint

local notation "Q" => Path.Homotopic.Quotient

/-- The space of paths starting at `o`, up to homotopy relative to the endpoints. -/
structure Class (o : Y) where
  dest : Y
  route : Q o dest

variable {o : Y}

/-- Extend a path class by paths contained in `V`. -/
def sheet (p : Class o) (V : Set Y) : Set (Class o) :=
  {q | ∃ γ : Path p.dest q.dest, (∀ t, γ t ∈ V) ∧
    q.route = p.route.trans (.mk γ)}

theorem mem_sheet {p : Class o} {V : Set Y} (hp : p.dest ∈ V) : p ∈ sheet p V :=
  ⟨Path.refl _, fun _ ↦ hp, by simp⟩

theorem sheet_mono {p : Class o} {U V : Set Y} (h : U ⊆ V) : sheet p U ⊆ sheet p V := by
  rintro q ⟨γ, hγ, he⟩
  exact ⟨γ, fun t ↦ h (hγ t), he⟩

instance : TopologicalSpace (Class o) where
  IsOpen T := ∀ p ∈ T, ∃ V : Set Y, IsOpen V ∧ p.dest ∈ V ∧ sheet p V ⊆ T
  isOpen_univ := fun _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, subset_univ _⟩
  isOpen_inter := by
    intro S T hS hT p hp
    obtain ⟨U, hu, hpU, hU⟩ := hS p hp.1
    obtain ⟨V, hv, hpV, hV⟩ := hT p hp.2
    exact ⟨U ∩ V, hu.inter hv, ⟨hpU, hpV⟩, fun _ h ↦
      ⟨hU (sheet_mono inter_subset_left h), hV (sheet_mono inter_subset_right h)⟩⟩
  isOpen_sUnion := by
    intro S hS p hp
    obtain ⟨T, hT, hpT⟩ := mem_sUnion.mp hp
    obtain ⟨V, hv, h, hvT⟩ := hS T hT p hpT
    exact ⟨V, hv, h, hvT.trans (subset_sUnion_of_mem hT)⟩

theorem sheet_open (p : Class o) {V : Set Y} (hV : IsOpen V) : IsOpen (sheet p V) := by
  rintro q ⟨γ, hγ, he⟩
  refine ⟨V, hV, γ.target ▸ hγ 1, ?_⟩
  rintro z ⟨δ, hδ, hf⟩
  refine ⟨γ.trans δ, ?_, by rw [hf, he]; simp⟩
  intro t
  have ht : (γ.trans δ) t ∈ range (γ.trans δ) := ⟨t, rfl⟩
  rw [Path.trans_range] at ht
  rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ hγ s
  · exact hs ▸ hδ s

theorem continuous_dest : Continuous (Class.dest : Class o → Y) := by
  refine continuous_def.mpr fun V hV p hp ↦ ⟨V, hV, hp, ?_⟩
  rintro q ⟨γ, hγ, _⟩
  exact show q.dest ∈ V by rw [← γ.target]; exact hγ 1

theorem open_dest [LocallyPathConnectedSpace Y] : IsOpenMap (Class.dest : Class o → Y) := by
  intro S hS
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨V, hv, hpV, hs⟩ := hS p hp
  apply mem_of_superset (pathComponentIn_mem_nhds (hv.mem_nhds hpV))
  rintro y ⟨γ, hγ⟩
  exact ⟨⟨y, p.route.trans (.mk γ)⟩, hs ⟨γ, hγ, rfl⟩, rfl⟩

private theorem routes_eq {V : Set Y} (hs : SimplyConnectedSpace V) {x y : Y}
    (γ δ : Path x y) (hγ : ∀ t, γ t ∈ V) (hδ : ∀ t, δ t ∈ V) :
    Path.Homotopic.Quotient.mk γ = .mk δ := by
  have hx : x ∈ V := by simpa using hγ 0
  have hy : y ∈ V := by simpa using hγ 1
  let lift (p : Path x y) (hp : ∀ t, p t ∈ V) : Path (⟨x, hx⟩ : V) ⟨y, hy⟩ :=
    { toFun := fun t ↦ ⟨p t, hp t⟩
      source' := by simp
      target' := by simp }
  exact congrArg (fun r ↦ Path.Homotopic.Quotient.map r
    (⟨Subtype.val, continuous_subtype_val⟩ : C(V, Y)))
    (Subsingleton.elim (.mk (lift γ hγ) : Q _ _) (.mk (lift δ hδ)))

theorem sheet_inj (p : Class o) {V : Set Y} (hs : SimplyConnectedSpace V) :
    InjOn Class.dest (sheet p V) := by
  rintro ⟨x, q⟩ ⟨γ, hγ, he⟩ ⟨y, r⟩ ⟨δ, hδ, hf⟩ hxy
  change x = y at hxy
  subst y
  have h : q = r := he.trans ((congrArg p.route.trans (routes_eq hs γ δ hγ hδ)).trans hf.symm)
  exact congrArg (Class.mk x) h

variable (localSC : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V)
include localSC

theorem local_inj : IsLocallyInjective (Class.dest : Class o → Y) := by
  intro p
  obtain ⟨V, hV, hp, hs⟩ := localSC p.dest
  exact ⟨sheet p V, sheet_open p hV, mem_sheet hp, sheet_inj p hs⟩

theorem separated : IsSeparatedMap (Class.dest : Class o → Y) := by
  rintro ⟨x, p⟩ ⟨y, q⟩ hxy hne
  change x = y at hxy
  subst y
  obtain ⟨V, hV, hx, hs⟩ := localSC x
  refine ⟨_, _, sheet_open ⟨x, p⟩ hV, sheet_open ⟨x, q⟩ hV, mem_sheet hx, mem_sheet hx,
    disjoint_left.mpr ?_⟩
  rintro z ⟨γ, hγ, he⟩ ⟨δ, hδ, hf⟩
  have h : p.trans (.mk γ) = q.trans (.mk γ) :=
    he.symm.trans (hf.trans (congrArg q.trans (routes_eq hs δ γ hδ hγ)))
  have hpq : p = q := by
    simpa using congrArg (fun r ↦ Path.Homotopic.Quotient.trans r (.mk γ.symm)) h
  exact hne (congrArg (Class.mk x) hpq)

omit localSC in
/-- On a simply connected source, append the image of any path to a fixed initial class. -/
theorem lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (f : C(X, Y))
    (x : X) (p : Q o (f x)) :
    ∃ g : X → Class o, Continuous g ∧ (∀ z, (g z).dest = f z) ∧
      ∀ z (γ : Path x z), g z = ⟨f z, p.trans (.mk (γ.map f.continuous))⟩ := by
  let g : X → Class o := fun z ↦
    ⟨f z, p.trans (.mk ((PathConnectedSpace.somePath x z).map f.continuous))⟩
  have he (z : X) (γ : Path x z) : g z = ⟨f z, p.trans (.mk (γ.map f.continuous))⟩ := by
    have h := (SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath x z) γ).map f
    exact congrArg (Class.mk _) (congrArg p.trans (Path.Homotopic.Quotient.eq.mpr h))
  refine ⟨g, continuous_def.mpr ?_, fun _ ↦ rfl, he⟩
  intro S hS
  refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
  obtain ⟨V, hv, hyV, hs⟩ := hS (g y) hy
  apply mem_of_superset (pathComponentIn_mem_nhds ((hv.preimage f.continuous).mem_nhds
    (show y ∈ f ⁻¹' V from hyV)))
  rintro z ⟨δ, hδ⟩
  change g z ∈ S
  rw [he z ((PathConnectedSpace.somePath x y).trans δ)]
  refine hs ⟨δ.map f.continuous, hδ, ?_⟩
  simp [g, Path.map_trans]

/-- A continuous choice of paths on `A` kills every loop in `A` in the ambient space.
The equality is obtained by comparing the chosen classes with transport along the loop. -/
theorem loop_of_section (s : X → Class o) (hs : Continuous s) (x : X) (γ : Path x x) :
    Path.Homotopic.Quotient.mk (γ.map (continuous_dest.comp hs)) = .refl _ := by
  let f : C(I, Y) := ⟨_, continuous_dest.comp (hs.comp γ.continuous)⟩
  let p := (s x).route
  have h₀ : f 0 = (s x).dest := congrArg (Class.dest ∘ s) γ.source
  have h₁ : f 1 = (s x).dest := congrArg (Class.dest ∘ s) γ.target
  let : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  let : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace
    ⟨0, unitInterval.zero_mem⟩
  obtain ⟨g, hg, he, h⟩ := lift f 0 (p.cast rfl h₀)
  have first : g 0 = s (γ 0) := by
    rw [h 0 (.refl _)]
    change Class.mk (s (γ 0)).dest ((p.cast rfl _).trans (.refl _)) = _
    rw [Path.Homotopic.Quotient.trans_refl]
    have init (z : X) (hz : z = x) :
        Class.mk (s z).dest (p.cast rfl (congrArg (Class.dest ∘ s) hz)) = s z := by
      subst z
      simp [p]
    exact init _ γ.source
  have eq := (separated localSC).eq_of_comp_eq (local_inj localSC) hg (hs.comp γ.continuous)
    (funext he) 0 first
  have last : g 1 = s x := by rw [eq, Function.comp_apply, γ.target]
  rw [h 1 Path.id] at last
  have final (a b : Y) (h₀ : a = (s x).dest) (h₁ : b = (s x).dest) (δ : Path a b)
      (hδ : Class.mk b ((p.cast rfl h₀).trans (.mk δ)) = s x) :
      Path.Homotopic.Quotient.mk (δ.cast h₀.symm h₁.symm) = .refl _ := by
    subst a b
    have hq : p.trans (.mk δ) = p := by
      conv_rhs at hδ => change Class.mk (s x).dest p
      simpa using (eq_of_heq (Class.mk.inj hδ).2)
    simpa [← Path.Homotopic.Quotient.trans_assoc] using congrArg p.symm.trans hq
  exact final _ _ h₀ h₁ (Path.id.map f.continuous) last

/-- A section over a compact set extends to some open neighbourhood. The extension
is obtained by inverting the endpoint projection near the compact image. -/
theorem thicken [T2Space Y] [LocallyPathConnectedSpace Y] {K : Set Y} (hk : IsCompact K)
    (s : Y → Class o) (hs : ContinuousOn s K) (he : ∀ y ∈ K, (s y).dest = y) :
    ∃ V : Set Y, IsOpen V ∧ K ⊆ V ∧ ∃ t : Y → Class o, ContinuousOn t V ∧
      (∀ y ∈ V, (t y).dest = y) ∧ EqOn t s K := by
  let : Nonempty (Class o) := ⟨⟨o, .refl _⟩⟩
  have inj : InjOn Class.dest (s '' K) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [he x hx, he y hy] at hxy
    exact congrArg s hxy
  obtain ⟨T, hT, hsub, hi⟩ := inj.exists_isOpen_superset (hk.image_of_continuousOn hs)
    (fun _ _ ↦ continuous_dest.continuousAt)
    (fun p _ ↦ isLocallyInjective_iff_nhds.mp (local_inj localSC) p)
  refine ⟨_, open_dest _ hT, fun y hy ↦ ⟨s y, hsub (mem_image_of_mem s hy), he y hy⟩,
    Function.invFunOn Class.dest T,
    (open_dest.domRestrict hT).continuousOn_image_of_leftInvOn hi.leftInvOn_invFunOn,
    fun _ hy ↦ (surjOn_image _ T).rightInvOn_invFunOn hy, ?_⟩
  intro x hx
  have h := hi.leftInvOn_invFunOn (hsub (mem_image_of_mem s hx))
  rwa [he x hx] at h

end Endpoint

/-- A geometric condition on a single fibre. Start with closed simply connected,
locally path connected pieces. Successive attachments have connected nonempty
intersection with the part already assembled. In particular no contraction of a
positive-dimensional exceptional component is required. -/
inductive FibreAssembly : Set X → Prop where
  | piece {A : Set X} (closed : IsClosed A) (sc : SimplyConnectedSpace A)
      (lpc : LocallyPathConnectedSpace A) : FibreAssembly A
  | glue {A B : Set X} (left : FibreAssembly A) (right : FibreAssembly B)
      (overlap : IsConnected (A ∩ B)) : FibreAssembly (A ∪ B)

namespace FibreAssembly

variable {A B K : Set X}

theorem closed (h : FibreAssembly K) : IsClosed K := by
  induction h with
  | piece hc _ _ => exact hc
  | glue _ _ _ ha hb => exact ha.union hb

theorem pathConnected (h : FibreAssembly K) : IsPathConnected K := by
  induction h with
  | piece _ hs _ => exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  | glue _ _ hi ha hb => exact ha.union hb hi.nonempty

theorem connected (h : FibreAssembly K) : IsConnected K := h.pathConnected.isConnected

open Endpoint

variable (localSC : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V)
variable {o : Y} {f : X → Y}

private def CanLift (o : Y) (f : X → Y) (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ p : Class o, p.dest = f x → ∃ s : X → Class o,
    ContinuousOn s K ∧ (∀ z ∈ K, (s z).dest = f z) ∧ s x = p

include localSC in
private theorem glue_at (ha : IsClosed A) (hb : IsClosed B) (hi : IsConnected (A ∩ B))
    (sa : CanLift o f A) (sb : CanLift o f B) {x : X} (hx : x ∈ A)
    (p : Class o) (hp : p.dest = f x) : ∃ s : X → Class o,
      ContinuousOn s (A ∪ B) ∧ (∀ z ∈ A ∪ B, (s z).dest = f z) ∧ s x = p := by
  classical
  obtain ⟨a, hca, hea, hax⟩ := sa x hx p hp
  obtain ⟨y, hy⟩ := hi.nonempty
  obtain ⟨b, hcb, heb, hby⟩ := sb y hy.2 (a y) (hea y hy.1)
  have eq : EqOn a b (A ∩ B) :=
    (separated localSC).eqOn_of_comp_eqOn (local_inj localSC) hi.isPreconnected
      (hca.mono inter_subset_left) (hcb.mono inter_subset_right)
      (fun z hz ↦ (hea z hz.1).trans (heb z hz.2).symm) hy hby.symm
  let s := A.piecewise a b
  have sa' : EqOn s a A := fun z hz ↦ piecewise_eq_of_mem _ _ _ hz
  have sb' : EqOn s b B := by
    intro z hz
    by_cases h : z ∈ A
    · exact (sa' h).trans (eq ⟨h, hz⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  refine ⟨s, (hca.congr sa').union_of_isClosed (hcb.congr sb') ha hb, ?_,
    (sa' hx).trans hax⟩
  rintro z (hz | hz)
  · rw [sa' hz, hea z hz]
  · rw [sb' hz, heb z hz]

include localSC in
/-- A map defined on the assembled fibre lifts to path classes. Agreement on the
whole attaching set follows by uniqueness of lifts there, not by an assumption on
loops in the union. -/
theorem lift_classes (h : FibreAssembly K) (hf : ContinuousOn f K) :
    ∀ x ∈ K, ∀ p : Class o, p.dest = f x → ∃ s : X → Class o,
      ContinuousOn s K ∧ (∀ z ∈ K, (s z).dest = f z) ∧ s x = p := by
  change CanLift o f K
  induction h with
  | @piece A _ hsc hlpc =>
    rintro x hx ⟨y, r⟩ hy
    change y = f x at hy
    subst y
    let u : C(A, Y) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨g, hg, he, h⟩ := Endpoint.lift u ⟨x, hx⟩ r
    let s := Function.extend Subtype.val g (fun _ ↦ Class.mk _ r)
    have eq (z : A) : s z.val = g z := Subtype.val_injective.extend_apply _ _ z
    refine ⟨s, continuousOn_iff_continuous_domRestrict.mpr (hg.congr (fun z ↦ (eq z).symm)), ?_, ?_⟩
    · intro z hz
      exact (congrArg Class.dest (eq ⟨z, hz⟩)).trans (he ⟨z, hz⟩)
    · refine (eq ⟨x, hx⟩).trans ((h _ (.refl _)).trans ?_)
      exact congrArg (Class.mk _) (Path.Homotopic.Quotient.trans_refl r)
  | @glue A B ha hb hi ia ib =>
    specialize ia (hf.mono subset_union_left)
    specialize ib (hf.mono subset_union_right)
    rintro x (hx | hx) p hp
    · exact glue_at localSC ha.closed hb.closed hi ia ib hx p hp
    · rw [union_comm]
      exact glue_at localSC hb.closed ha.closed (inter_comm A B ▸ hi) ib ia hx p hp

end FibreAssembly

/-- A section of endpoint classes above `f` annihilates the induced map on π₁. -/
theorem Endpoint.map_eq_one {o : Y}
    (localSC : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V)
    (f : C(X, Y)) (s : X → Endpoint.Class o) (hs : Continuous s)
    (he : ∀ x, (s x).dest = f x) (x : X) (γ : FundamentalGroup X x) :
    FundamentalGroup.map f x γ = 1 := by
  have ef : f = ⟨_, Endpoint.continuous_dest.comp hs⟩ := ContinuousMap.ext fun y ↦ (he y).symm
  subst f
  change FundamentalGroup.fromPath (γ.toPath.map _) = _
  generalize γ.toPath = p
  induction p with
  | mk δ => exact congrArg FundamentalGroup.fromPath (Endpoint.loop_of_section localSC s hs x δ)

/-- Pull back a small convex ball in a chart. -/
theorem contractible_chart_inside (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] (y : Y) {N : Set Y} (hn : N ∈ 𝓝 y) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ N ∧ ContractibleSpace V := by
  let e := chartAt E y
  have hy : y ∈ e.source := mem_chart_source E y
  have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hy] using (e.continuousAt_symm (e.map_source hy)).tendsto
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (e.open_target.mem_nhds (e.map_source hy)) (ht hn))
  let d := e.symm.restrOpen (Metric.ball (e y) r) Metric.isOpen_ball
  have he : d.source = Metric.ball (e y) r :=
    inter_eq_self_of_subset_right (fun z hz ↦ (hball hz).1)
  have hc : ContractibleSpace d.source := by
    rw [he]
    exact (convex_ball (e y) r).contractibleSpace ⟨e y, Metric.mem_ball_self hr⟩
  refine ⟨d.target, d.open_target, ?_, ?_, d.toHomeomorphSourceTarget.contractibleSpace_iff.mp hc⟩
  · have h := d.map_source (show e y ∈ d.source from he.symm ▸ Metric.mem_ball_self hr)
    change e.symm (e y) ∈ d.target at h
    rwa [e.left_inv hy] at h
  · intro z hz
    have h := (hball (show d.symm z ∈ Metric.ball (e y) r from he ▸ d.map_target hz)).2
    change d (d.symm z) ∈ N at h
    rwa [d.right_inv hz] at h

/-- A compact assembled fibre has arbitrarily small neighbourhoods whose loops contract
in the given open `N`. This also applies when the fibre itself is not contractible. -/
theorem FibreAssembly.shrink (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [T2Space Y] {K N : Set Y} (h : FibreAssembly K)
    (hk : IsCompact K) (hn : IsOpen N) (hkn : K ⊆ N) :
    ∃ V : Set Y, IsOpen V ∧ K ⊆ V ∧ ∃ hvn : V ⊆ N,
      ∀ x : V, ∀ γ : FundamentalGroup V x,
        FundamentalGroup.map (ContinuousMap.inclusion hvn) x γ = 1 := by
  classical
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  let : LocallyPathConnectedSpace N := hn.locallyPathConnectedSpace
  have sc (y : N) : ∃ V : Set N, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V := by
    obtain ⟨U, hu, hy, hsub, hc⟩ := contractible_chart_inside E y.val (hn.mem_nhds y.property)
    refine ⟨Subtype.val ⁻¹' U, hu.preimage continuous_subtype_val, hy, ?_⟩
    apply IsEmbedding.subtypeVal.isSimplyConnected_image.mp
    rw [image_preimage_eq_of_subset (show U ⊆ range (Subtype.val : N → Y) from
      fun z hz ↦ ⟨⟨z, hsub hz⟩, rfl⟩)]
    exact (inferInstance : SimplyConnectedSpace U)
  obtain ⟨a, ha⟩ := h.connected.nonempty
  let o : N := ⟨a, hkn ha⟩
  let f : Y → N := fun y ↦ if hy : y ∈ N then ⟨y, hy⟩ else o
  have hf (y : N) : f y.val = y := by simp [f, y.property]
  have hc : ContinuousOn f K := by
    apply ContinuousOn.mono (s := N) _ hkn
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_id.congr fun y ↦ (hf y).symm)
  obtain ⟨s, hs, he, _⟩ := h.lift_classes sc hc a ha (Endpoint.Class.mk o (.refl o)) (hf o).symm
  let L : Set N := Subtype.val ⁻¹' K
  have hl : IsCompact L := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    exact (image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : N → Y) from
      fun z hz ↦ ⟨⟨z, hkn hz⟩, rfl⟩)).symm ▸ hk
  obtain ⟨W, hw, hlw, t, ht, het, _⟩ := Endpoint.thicken sc hl (s ∘ Subtype.val)
    (hs.comp continuous_subtype_val.continuousOn (fun _ hy ↦ hy))
    (fun y hy ↦ (he y.val hy).trans (hf y))
  let V := Subtype.val '' W
  have hvn : V ⊆ N := by rintro _ ⟨y, _, rfl⟩; exact y.property
  let i := ContinuousMap.inclusion hvn
  have hi (y : V) : i y ∈ W := by
    obtain ⟨z, hz, he⟩ := y.property
    exact (show z = i y from Subtype.ext he) ▸ hz
  exact ⟨V, hn.isOpenMap_subtype_val _ hw, fun z hz ↦ ⟨⟨z, hkn hz⟩, hlw hz, rfl⟩, hvn,
    Endpoint.map_eq_one sc i (t ∘ i) (ht.comp_continuous i.continuous hi) (fun y ↦ het _ (hi y))⟩

/-- Shrink downstairs so that the *whole* inverse image lies in the prescribed open set. -/
theorem shrink_under_closed_map {π : Y → X} (hπ : IsClosedMap π) {x : X} {V : Set Y}
    (hv : IsOpen V) (hk : π ⁻¹' {x} ⊆ V) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ π ⁻¹' U ⊆ V := by
  refine ⟨(π '' Vᶜ)ᶜ, (hπ _ hv.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, hy, he⟩
    exact hy (hk he)
  · intro y hy
    by_contra h
    exact hy ⟨y, h, rfl⟩

private theorem fundamental_comp {R S T : Type*} [TopologicalSpace R] [TopologicalSpace S]
    [TopologicalSpace T] (g : C(S, T)) (f : C(R, S)) (a : R) (p : FundamentalGroup R a) :
    FundamentalGroup.map (g.comp f) a p =
      FundamentalGroup.map g (f a) (FundamentalGroup.map f a p) :=
  congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.map_comp (p := p.toPath) (f := f) (g := g))

/-- Restrict the source and enlarge the target of a π₁-trivial inclusion. -/
theorem restrict_trivial_map {A B : Set Y} {C D : Set Y}
    (hab : A ⊆ B) (hbc : B ⊆ C) (hcd : C ⊆ D)
    (h : ∀ x : B, ∀ γ : FundamentalGroup B x,
      FundamentalGroup.map (ContinuousMap.inclusion hbc) x γ = 1)
    (x : A) (γ : FundamentalGroup A x) :
    FundamentalGroup.map (ContinuousMap.inclusion (hab.trans (hbc.trans hcd))) x γ = 1 := by
  let i := ContinuousMap.inclusion hab
  let j := ContinuousMap.inclusion hbc
  let k := ContinuousMap.inclusion hcd
  refine (fundamental_comp k (j.comp i) x γ).trans ?_
  rw [fundamental_comp j i x γ, show FundamentalGroup.map j (i x) (FundamentalGroup.map i x γ) = 1
    from h _ _, map_one]
  rfl

/-- A proper resolution with an assembled exceptional fibre. No regularity of `X`
or global π₁ comparison is used. `M` may be any prescribed base neighbourhood. -/
theorem resolution_neighborhood (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [T2Space Y] (π : Y → X) (hπ : IsProperMap π) (x : X)
    (ha : FibreAssembly (π ⁻¹' {x})) {N : Set Y} (hn : IsOpen N) (hk : π ⁻¹' {x} ⊆ N)
    {M : Set X} (hm : M ∈ 𝓝 x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ M ∧ ∃ hu : π ⁻¹' U ⊆ N,
      ∀ z : ↥(π ⁻¹' U), ∀ γ : FundamentalGroup ↥(π ⁻¹' U) z,
        FundamentalGroup.map (ContinuousMap.inclusion hu) z γ = 1 := by
  obtain ⟨V, hv, hkv, hvn, hzero⟩ := ha.shrink E (hπ.isCompact_preimage isCompact_singleton) hn hk
  obtain ⟨W, hw, hxw, hwv⟩ := shrink_under_closed_map hπ.isClosedMap hv hkv
  have hsub : π ⁻¹' (W ∩ interior M) ⊆ V := (preimage_mono inter_subset_left).trans hwv
  exact ⟨_, hw.inter isOpen_interior, ⟨hxw, mem_interior_iff_mem_nhds.mpr hm⟩,
    inter_subset_right.trans interior_subset, hsub.trans hvn,
    restrict_trivial_map hsub hvn Subset.rfl hzero⟩

/-- On a single smaller saturated neighbourhood, every prescribed germ in any covering of
`Y` extends. We use the component containing the fibre before shrinking again. No
connectedness hypothesis on nearby fibres, base chart or inverse image is needed. -/
theorem resolution_lift_near_fibre (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [T2Space Y] (π : Y → X) (hπ : IsProperMap π) (x : X)
    (ha : FibreAssembly (π ⁻¹' {x})) {N : Set Y} (hn : IsOpen N) (hk : π ⁻¹' {x} ⊆ N)
    {M : Set X} (hm : M ∈ 𝓝 x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ M ∧ π ⁻¹' U ⊆ N ∧
      ∀ {Z : Type*} [TopologicalSpace Z] {p : Z → Y}, IsCoveringMap p →
      ∀ z : ↥(π ⁻¹' U), ∀ e : Z, p e = z.val →
        ∃ F : C(↥(π ⁻¹' U), Z), F z = e ∧ ∀ w, p (F w) = w.val := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  obtain ⟨W, hw, hxw, hwm, hnW, hzero⟩ := resolution_neighborhood E π hπ x ha hn hk hm
  obtain ⟨a, ha'⟩ := ha.connected.nonempty
  have haw : π a ∈ W := (show π a = x from ha').symm ▸ hxw
  let V := pathComponentIn (π ⁻¹' W) a
  have hv : IsOpen V := (hw.preimage hπ.continuous).pathComponentIn a
  have hkv : π ⁻¹' {x} ⊆ V := ha.pathConnected.subset_pathComponentIn ha'
    (preimage_mono (singleton_subset_iff.mpr hxw))
  have hvw : V ⊆ π ⁻¹' W := pathComponentIn_subset
  obtain ⟨B, hb, hxb, hbv⟩ := shrink_under_closed_map hπ.isClosedMap hv hkv
  have huv : π ⁻¹' (B ∩ W) ⊆ V := (preimage_mono inter_subset_left).trans hbv
  refine ⟨B ∩ W, hb.inter hw, ⟨hxb, hxw⟩, inter_subset_right.trans hwm,
    huv.trans (hvw.trans hnW), ?_⟩
  intro Z _ p cov z e he
  let i := ContinuousMap.inclusion huv
  let j := ContinuousMap.inclusion (hvw.trans hnW)
  let k : C(N, Y) := ⟨_, continuous_subtype_val⟩
  let : LocallyPathConnectedSpace V := hv.locallyPathConnectedSpace
  let : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_pathComponentIn (show a ∈ π ⁻¹' W from haw))
  obtain ⟨F, ⟨hF, h⟩, _⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
    (f := k.comp j) (a₀ := i z) (e₀ := e) he (by
      rintro _ ⟨γ, rfl⟩
      have hz : FundamentalGroup.map j (i z) γ = 1 :=
        restrict_trivial_map hvw hnW Subset.rfl hzero (i z) γ
      rw [fundamental_comp, hz, map_one]
      exact Subgroup.one_mem _)
  exact ⟨F.comp i, hF, fun w ↦ congrFun h (i w)⟩

end Q478.Res
