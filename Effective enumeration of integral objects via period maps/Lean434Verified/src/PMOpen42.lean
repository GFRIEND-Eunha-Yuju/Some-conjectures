import PMArrows42
import SixKltFibre

/-!
# §6. Local descent on the two actual étale base changes

The resolved endpoint need not be open. Factor it through the analytic points
of the scheme pullback along the original étale endpoint. The first map is
proper with connected fibres; only the second map is required to be étale.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.PathGeneration Positive.TransportAdapter Positive.Active
open Q478.Res Q478.Res.Glue OAI.NumberTheory.Vojta.Geometry
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated
local notation "s₀" => Sp.pt (RingHom.id ℂ)

namespace ArrowGraph

/-- A modification of a smooth chart has connected fibres. The dense open
is specified algebraically; the map itself only needs analytic properness. -/
theorem connected_chart {X : Scheme.{0}} {π : X ⟶ Sp ℂ} [Smooth π]
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {g : Y → π.An s₀}
    (pg : IsProperMap g) (sg : Function.Surjective g) (U : X.Opens)
    (ig : InjOn g (g ⁻¹' locus U.ι π s₀)) (dg : Dense (g ⁻¹' locus U.ι π s₀))
    (x : π.An s₀) : _root_.IsConnected (g ⁻¹' {x}) := by
  have du : DenseRange U.ι := by
    have dd := sg.denseRange.dense_image pg.continuous dg
    refine ((π.denseRange_anSupport s₀).dense_image (π.anSupport s₀).continuous dd).mono ?_
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact hz
  have hn : nnNormal X := fun a ↦ ⟨(π.smoothAt a).isDomain, normal_of_smooth π a⟩
  let j := X.affineCover.f (X.affineCover.idx x.val.support)
  exact KltFibre.connected_over_chart (π := π) (i := U.ι) inferInstance du pg sg ig dg j
    (nnNormal_of_open j hn) x (X.affineCover.covers x.val.support)

section Local
variable {T C X L : Type} [TopologicalSpace T] [TopologicalSpace C] [TopologicalSpace X]
    {g : T → C} {c : C → X} {k : T → X}

/-- An unrestricted germ can be tested on a *single entire* modification
fibre. No regularity of the functions or their codomain is needed. -/
theorem eventually_fibre (pg : IsProperMap g) (sg : Function.Surjective g)
    (ec : IsLocalHomeomorph c) (fac : ∀ z, c (g z) = k z) (a : C) (P : X → Prop) :
    (∀ᶠ x in 𝓝 (c a), P x) ↔ ∀ z, g z = a → ∀ᶠ t in 𝓝 z, P (k t) := by
  rw [← ec.map_nhds_eq a,eventually_map]
  constructor
  · intro h z hz
    subst a
    simpa only [fac] using (pg.continuous.tendsto z).eventually h
  · intro h
    have nh := pg.isClosedMap.eventually_nhds_fiber (p := fun t ↦ P (k t)) a h
    filter_upwards [nh] with b hb
    obtain ⟨y,rfl⟩ := sg b
    rw [fac]
    exact hb y rfl

/-- The precise obstruction to testing arbitrary germs at one chosen lift:
a second point of the same modification fibre. This is a pointwise statement,
not merely a characterization of global openness. -/
theorem nhds_iff_unique [T2Space T] (pg : IsProperMap g) (sg : Function.Surjective g)
    (ec : IsLocalHomeomorph c) (fac : ∀ z, c (g z) = k z) {G : Set T} (dg : Dense G)
    (ig : ∀ u ∈ G, ∀ v, g u = g v → u = v) (z : T) :
    map k (𝓝 z) = 𝓝 (k z) ↔ ∀ y, g y = g z → y = z := by
  have ck : Continuous k := (funext fac : c ∘ g = k) ▸ ec.continuous.comp pg.continuous
  constructor
  · intro h y ey
    by_contra ne
    obtain ⟨U,V,ou,ov,hy,hz,dis⟩ := t2_separation ne
    obtain ⟨W,ow,hw,iw⟩ := ec.isLocallyInjective (g z)
    have op := ow.preimage pg.continuous
    have hm : k '' (V ∩ g ⁻¹' W) ∈ 𝓝 (k y) := by
      rw [← fac y,ey,fac,← h,mem_map]
      exact mem_of_superset ((ov.inter op).mem_nhds ⟨hz,hw⟩) (subset_preimage_image k _)
    obtain ⟨a,ha,⟨hau,haw⟩,b,⟨hb,hbw⟩,eq⟩ := dg.inter_nhds_nonempty
      (inter_mem ((ou.inter op).mem_nhds ⟨hy,show g y ∈ W by rwa [ey]⟩)
        (ck.continuousAt.preimage_mem_nhds hm))
    have e : a = b := ig a ha b (iw haw hbw (by rw [fac,fac,eq]))
    exact disjoint_left.mp dis hau (e.symm ▸ hb)
  · intro h
    apply le_antisymm (ck.tendsto z)
    intro S hs
    change ∀ᶠ x in 𝓝 (k z), x ∈ S
    rw [← fac z]
    apply (eventually_fibre pg sg ec fac (g z) (· ∈ S)).mpr
    exact fun y hy ↦ h y hy ▸ (show ∀ᶠ t in 𝓝 z, k t ∈ S from hs)

/-- Sections of a covering descend uniquely along the modification on
*every* subset of the chart, even if the subset is an exceptional stratum. -/
theorem descend_section [TopologicalSpace L] {π : L → X} (cov : IsCoveringMap π)
    (pg : IsProperMap g) (sg : Function.Surjective g)
    (cg : ∀ a, _root_.IsConnected (g ⁻¹' {a})) (fac : ∀ z, c (g z) = k z)
    (U : Set C) (F : ↥(g ⁻¹' U) → L) (cf : Continuous F) (ef : ∀ z, π (F z) = k z.val) :
    ∃! H : ↥U → L, Continuous H ∧ (∀ a, π (H a) = c a.val) ∧ H ∘ U.restrictPreimage g = F := by
  let r := U.restrictPreimage g
  have sr : Function.Surjective r := sg.restrictPreimage U
  have pr := pg.restrictPreimage U
  have eq (x y : ↥(g ⁻¹' U)) (h : r x = r y) : F x = F y := by
    let a := g x.val
    let S := g ⁻¹' {a}
    have : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp (cg a)
    let j : ↥S → ↥(g ⁻¹' U) := fun t ↦ ⟨t.val, show g t.val ∈ U by
      rw [show g t.val = a from t.property]; exact x.property⟩
    have cj : Continuous j := continuous_subtype_val.subtype_mk _
    have comp : π ∘ (F ∘ j) = π ∘ (fun _ : ↥S ↦ F x) := by
      funext t
      simp only [Function.comp_apply,ef,← fac]
      exact congrArg c (show g t.val = a from t.property)
    have ee := cov.eq_of_comp_eq (cf.comp cj) continuous_const comp ⟨x.val,rfl⟩ rfl
    exact (congrFun ee ⟨y.val,(congrArg Subtype.val h).symm⟩).symm
  let H := F ∘ Function.surjInv sr
  have hf : H ∘ r = F := funext fun z ↦ eq _ _ (Function.surjInv_eq sr (r z))
  refine ⟨H,⟨(pr.isClosedMap.isQuotientMap pr.continuous sr).continuous_iff.mpr (hf.symm ▸ cf),?_,hf⟩,?_⟩
  · intro a
    obtain ⟨z,rfl⟩ := sr a
    rw [show H (r z) = F z from congrFun hf z,ef,← fac]
    rfl
  · intro H' h'
    exact funext fun a ↦ by
      obtain ⟨z,rfl⟩ := sr a
      exact congrFun (h'.2.2.trans hf.symm) z
end Local

/-- Faithfulness for arbitrary scalar holomorphic germs at a *single*
resolved point. Only a nonempty open part of each image is needed. -/
theorem hol_germ {X : Scheme.{0}} {π : X ⟶ Sp ℂ} [Smooth π]
    {T : Type} [TopologicalSpace T] {k : T → π.An s₀}
    (ck : Continuous k) (ik : NodeCharts.HasOpenImagePart k) (z : T)
    {F G : π.An s₀ → ℂ} (hf : HolAt F (k z)) (hg : HolAt G (k z)) :
    F ∘ k =ᶠ[𝓝 z] G ∘ k ↔ F =ᶠ[𝓝 (k z)] G := by
  refine ⟨fun eq ↦ ?_,fun eq ↦ eq.comp_tendsto ck.continuousAt⟩
  obtain ⟨c,hc⟩ := (π.smoothAt (k z).val.support).hasDim_an (x := k z)
  have htc := c.map_source hc
  have ha : AnalyticAt ℂ (F ∘ c.symm) (c (k z)) := by
    apply RegAt.analyticAt
    exact (show HolAt F (c.symm (c (k z))) by rwa [c.left_inv hc]).comp (c.symm_regAt htc)
  have hb : AnalyticAt ℂ (G ∘ c.symm) (c (k z)) := by
    apply RegAt.analyticAt
    exact (show HolAt G (c.symm (c (k z))) by rwa [c.left_inv hc]).comp (c.symm_regAt htc)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hb.eventually_analyticAt)
  let D := Metric.ball (c (k z)) r
  have hh : c.source ∩ c ⁻¹' D ∈ 𝓝 (k z) := inter_mem (c.open_source.mem_nhds hc)
    ((c.regAt hc).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨O,so,oo,hz⟩ := mem_nhds_iff.mp (inter_mem (ck.continuousAt.preimage_mem_nhds hh) eq)
  obtain ⟨U,ou,⟨x,hx⟩,su⟩ := ik O oo ⟨z,hz⟩
  have hU (y) (hy : y ∈ U) : y ∈ c.source ∩ c ⁻¹' D ∧ F y = G y := by
    obtain ⟨t,ht,rfl⟩ := su hy
    exact so ht
  have hx' := (hU x hx).1
  have he : F ∘ c.symm =ᶠ[𝓝 (c x)] G ∘ c.symm := by
    have hu : c.symm (c x) ∈ U := by rwa [c.left_inv hx'.1]
    exact ((c.symm_regAt (c.map_source hx'.1)).continuousAt.eventually
      (ou.eventually_mem hu)).mono fun y hy ↦ (hU _ hy).2
  have af : AnalyticOnNhd ℂ (F ∘ c.symm) D := fun _ h ↦ (sub h).1
  have ag : AnalyticOnNhd ℂ (G ∘ c.symm) D := fun _ h ↦ (sub h).2
  have hall := af.eqOn_of_preconnected_of_eventuallyEq ag (convex_ball _ _).isPreconnected hx'.2 he
  filter_upwards [hh] with y hy
  simpa only [Function.comp_apply,c.left_inv hy.1] using hall hy.2
end ArrowGraph

namespace Part.Arrows
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} (E : A.Arrows)

section Endpoint
variable {m : B.R ⟶ B.U} {k : E.T.Y ⟶ A.N.Y}
    (w : k ≫ A.q = E.d ≫ m) (wk : k ≫ A.N.π = E.T.π)

abbrev BaseChange (A : Part I J f hp) (m : B.R ⟶ B.U) :=
  (pullback.fst A.q m ≫ A.N.π).An s₀

abbrev chart (A : Part I J f hp) (m : B.R ⟶ B.U) : BaseChange A m → A.N.π.An s₀ :=
  (pullback.fst A.q m).an rfl

theorem chart_etale (A : Part I J f hp) (m : B.R ⟶ B.U) [Etale m] :
    IsLocalHomeomorph (chart A m) := (pullback.fst A.q m).isLocalHomeomorph_an rfl

include wk in
theorem over_change : pullback.lift k E.d w ≫ pullback.fst A.q m ≫ A.N.π = E.T.π := by
  rw [← Category.assoc (pullback.lift k E.d w),pullback.lift_fst,wk]

abbrev toChange : E.T.π.An s₀ → BaseChange A m :=
  (pullback.lift k E.d w).an (E.over_change w wk)

theorem change_fst (z : E.T.π.An s₀) : chart A m (E.toChange w wk z) = k.an wk z := by
  apply Subtype.ext
  change (pullback.fst A.q m).pt ((pullback.lift k E.d w).pt z.val) = k.pt z.val
  rw [← Scheme.pt.pt_comp,pullback.lift_fst]

theorem over_arrow (A : Part I J f hp) (wm : m ≫ I.obj.π = I.arr.π) :
    pullback.snd A.q m ≫ I.arr.π = pullback.fst A.q m ≫ A.N.π := by
  rw [← wm,← Category.assoc,← pullback.condition,Category.assoc,A.resolves.over]

variable (wm : m ≫ I.obj.π = I.arr.π)

abbrev arrowOf (A : Part I J f hp) {m : B.R ⟶ B.U} (wm : m ≫ I.obj.π = I.arr.π) :
    BaseChange A m → I.arr.ratPt := (pullback.snd A.q m).an (over_arrow A wm)

theorem change_snd (z : E.T.π.An s₀) : arrowOf A wm (E.toChange w wk z) = E.down z := by
  apply Subtype.ext
  change (pullback.snd A.q m).pt ((pullback.lift k E.d w).pt z.val) = E.d.pt z.val
  rw [← Scheme.pt.pt_comp,pullback.lift_snd]

theorem change_ext {a b : BaseChange A m} (h : chart A m a = chart A m b)
    (h' : arrowOf A wm a = arrowOf A wm b) : a = b := by
  apply Subtype.ext
  apply Scheme.pt.ext
  apply pullback.hom_ext
  · exact congrArg Scheme.pt.hom (congrArg Subtype.val h)
  · exact congrArg Scheme.pt.hom (congrArg Subtype.val h')

include wm in
theorem change_proper : IsProperMap (E.toChange w wk) := by
  have : IsSFT I.arr.π := I.arrFT
  have : IsProjective A.q := A.resolves.projective
  have := IsProjective.isProper A.q
  have : IsSeparated A.q := inferInstance
  have : IsSeparated (pullback.fst A.q m ≫ A.N.π) := by
    rw [← over_arrow A wm]
    infer_instance
  apply isProperMap_of_comp_of_t2 (g := arrowOf A wm)
    ((pullback.lift k E.d w).continuous_an _) ((pullback.snd A.q m).continuous_an _)
  rw [show arrowOf A wm ∘ E.toChange w wk = E.down from funext (E.change_snd w wk wm)]
  exact E.down_resolution.2.2.1

variable [Etale m]

include wm in
theorem change_surjective : Function.Surjective (E.toChange w wk) := by
  have := IsQuasiProjective.isSeparated A.N.π
  have : IsSFT I.arr.π := I.arrFT
  obtain ⟨_,_,cq,_,iq,dq⟩ := analytic_resolution A.resolves s₀ A.dense
  obtain ⟨_,_,pd,sd,_⟩ := E.down_resolution
  have comm (z : E.T.π.An s₀) : A.q.an A.resolves.over (k.an wk z) = m.an wm (E.down z) := by
    apply Subtype.ext
    change A.q.pt (k.pt z.val) = m.pt (E.d.pt z.val)
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,w]
  intro a
  have ha : A.q.an A.resolves.over (chart A m a) = m.an wm (arrowOf A wm a) := by
    apply Subtype.ext
    change A.q.pt ((pullback.fst A.q m).pt a.val) = m.pt ((pullback.snd A.q m).pt a.val)
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,pullback.condition]
  obtain ⟨z,hz,hd⟩ := ArrowGraph.fill pd sd (m.isOpenMap_an wm) cq.continuous iq dq
    (k.continuous_an wk) comm _ _ ha
  exact ⟨z,change_ext wm ((E.change_fst w wk z).trans hz) ((E.change_snd w wk wm z).trans hd)⟩

include wm in
theorem change_connected (a : BaseChange A m) :
    _root_.IsConnected (E.toChange w wk ⁻¹' {a}) := by
  have := IsQuasiProjective.isSeparated E.T.π
  let U := pullback.snd A.q m ⁻¹ᵁ A.arrowOpen
  have eq : E.toChange w wk ⁻¹' locus U.ι (pullback.fst A.q m ≫ A.N.π) s₀ =
      E.down ⁻¹' regularArr A := by
    ext z
    change ((pullback.lift k E.d w).pt z.val).support ∈ range U.ι ↔
      (E.d.pt z.val).support ∈ range A.arrowOpen.ι
    rw [U.range_ι,A.arrowOpen.range_ι,Scheme.pt.support_pt,Scheme.pt.support_pt]
    change pullback.snd A.q m (pullback.lift k E.d w z.val.support) ∈ A.arrowOpen ↔ _
    rw [← Scheme.Hom.comp_apply,pullback.lift_snd]
    rfl
  refine ArrowGraph.connected_chart (E.change_proper w wk wm) (E.change_surjective w wk wm) U ?_ ?_ a
  · rw [eq]
    intro x hx y hy h
    exact E.down_resolution.2.2.2.2.1 hx hy (by rw [← E.change_snd w wk wm x,h,E.change_snd])
  · rw [eq]
    exact E.down_resolution.2.2.2.2.2

omit [Etale m] in
include wm in
theorem same_change (y z : E.T.π.An s₀) : E.toChange w wk y = E.toChange w wk z ↔
    k.an wk y = k.an wk z ∧ E.down y = E.down z := by
  rw [← E.change_fst w wk y,← E.change_fst w wk z,← E.change_snd w wk wm y,
    ← E.change_snd w wk wm z]
  exact ⟨fun h ↦ ⟨congrArg _ h,congrArg _ h⟩, fun h ↦ change_ext wm h.1 h.2⟩

include w wm in
theorem change_nhds (z : E.T.π.An s₀) :
    map (k.an wk) (𝓝 z) = 𝓝 (k.an wk z) ↔
      ∀ y, k.an wk y = k.an wk z → E.down y = E.down z → y = z := by
  have := IsQuasiProjective.isSeparated E.T.π
  obtain ⟨_,_,_,_,id',dd⟩ := E.down_resolution
  have ig (u) (hu : u ∈ E.down ⁻¹' regularArr A) (v) (e : E.toChange w wk u = E.toChange w wk v) :
      u = v := by
    have he := ((E.same_change w wk wm u v).mp e).2
    exact id' hu (by rw [mem_preimage,← he]; exact hu) he
  rw [ArrowGraph.nhds_iff_unique (E.change_proper w wk wm) (E.change_surjective w wk wm)
    (chart_etale A m) (E.change_fst w wk) dd ig z]
  simp only [E.same_change w wk wm,and_imp]

include w wm in
theorem change_germ {D : Type*} (F G : A.N.π.An s₀ → D) (z : E.T.π.An s₀) :
    F =ᶠ[𝓝 (k.an wk z)] G ↔ ∀ y, k.an wk y = k.an wk z → E.down y = E.down z →
      F ∘ k.an wk =ᶠ[𝓝 y] G ∘ k.an wk := by
  have h := ArrowGraph.eventually_fibre (E.change_proper w wk wm) (E.change_surjective w wk wm)
    (chart_etale A m) (E.change_fst w wk) (E.toChange w wk z) (fun x ↦ F x = G x)
  rw [E.change_fst] at h
  simp only [E.same_change w wk wm,and_imp] at h
  exact h

include wm in
theorem change_sections {L : Type} [TopologicalSpace L] {π : L → A.N.π.An s₀}
    (cov : IsCoveringMap π) (U : Set (BaseChange A m))
    (F : ↥(E.toChange w wk ⁻¹' U) → L) (cf : Continuous F) (ef : ∀ z, π (F z) = k.an wk z.val) :
    ∃! H : ↥U → L, Continuous H ∧ (∀ a, π (H a) = chart A m a.val) ∧
      H ∘ U.restrictPreimage (E.toChange w wk) = F :=
  ArrowGraph.descend_section cov (E.change_proper w wk wm) (E.change_surjective w wk wm)
    (E.change_connected w wk wm) (E.change_fst w wk) U F cf ef
end Endpoint

abbrev srcChange := E.toChange E.left E.wu
abbrev tgtChange := E.toChange E.right E.wv

/-- Exactly the obstruction to upgrading the original resolved maps to open maps. -/
theorem open_iff_unique :
    (IsOpenMap E.srcUp ↔ Function.Injective E.srcChange) ∧
    (IsOpenMap E.tgtUp ↔ Function.Injective E.tgtChange) := by
  constructor
  · constructor
    · intro h y z e
      exact (E.change_nhds E.left E.wu rfl z).mp (h.map_nhds_eq E.cont_srcUp.continuousAt)
        y ((E.same_change E.left E.wu rfl y z).mp e).1 ((E.same_change E.left E.wu rfl y z).mp e).2
    · intro h
      exact isOpenMap_iff_nhds_le.mpr fun z ↦ ((E.change_nhds E.left E.wu rfl z).mpr
        fun y hs hd ↦ h ((E.same_change E.left E.wu rfl y z).mpr ⟨hs,hd⟩)).ge
  · constructor
    · intro h y z e
      exact (E.change_nhds E.right E.wv I.compat.symm z).mp (h.map_nhds_eq E.cont_tgtUp.continuousAt)
        y ((E.same_change E.right E.wv I.compat.symm y z).mp e).1
          ((E.same_change E.right E.wv I.compat.symm y z).mp e).2
    · intro h
      exact isOpenMap_iff_nhds_le.mpr fun z ↦ ((E.change_nhds E.right E.wv I.compat.symm z).mpr
        fun y hs hd ↦ h ((E.same_change E.right E.wv I.compat.symm y z).mpr ⟨hs,hd⟩)).ge

/-- On the dense isomorphism open *both* endpoints are open at every point. -/
theorem regular_nhds (z : E.T.π.An s₀) (hz : E.down z ∈ regularArr A) :
    map E.srcUp (𝓝 z) = 𝓝 (E.srcUp z) ∧ map E.tgtUp (𝓝 z) = 𝓝 (E.tgtUp z) := by
  have h (y) (e : E.down y = E.down z) : y = z :=
    E.down_resolution.2.2.2.2.1 (by rw [mem_preimage,e]; exact hz) hz e
  exact ⟨(E.change_nhds E.left E.wu rfl z).mpr (fun y _ ↦ h y),
    (E.change_nhds E.right E.wv I.compat.symm z).mpr (fun y _ ↦ h y)⟩

/-- Arbitrary functions, not just horizontal representatives or continuous
functions. One only needs the fibre over the given arrow and endpoint. -/
theorem endpoint_germs {D : Type*} (F G : A.N.π.An s₀ → D) (z : E.T.π.An s₀) :
    (F =ᶠ[𝓝 (E.srcUp z)] G ↔ ∀ y, E.srcUp y = E.srcUp z → E.down y = E.down z →
      F ∘ E.srcUp =ᶠ[𝓝 y] G ∘ E.srcUp) ∧
    (F =ᶠ[𝓝 (E.tgtUp z)] G ↔ ∀ y, E.tgtUp y = E.tgtUp z → E.down y = E.down z →
      F ∘ E.tgtUp =ᶠ[𝓝 y] G ∘ E.tgtUp) :=
  ⟨E.change_germ E.left E.wu rfl F G z,E.change_germ E.right E.wv I.compat.symm F G z⟩

/-- Single-point detection at both endpoints without an openness hypothesis. -/
theorem endpoint_hol (z : E.T.π.An s₀) (F G : A.N.π.An s₀ → ℂ) :
    (HolAt F (E.srcUp z) → HolAt G (E.srcUp z) →
      (F ∘ E.srcUp =ᶠ[𝓝 z] G ∘ E.srcUp ↔ F =ᶠ[𝓝 (E.srcUp z)] G)) ∧
    (HolAt F (E.tgtUp z) → HolAt G (E.tgtUp z) →
      (F ∘ E.tgtUp =ᶠ[𝓝 z] G ∘ E.tgtUp ↔ F =ᶠ[𝓝 (E.tgtUp z)] G)) :=
  ⟨fun hf hg ↦ ArrowGraph.hol_germ E.cont_srcUp E.endpoint_images.1 z hf hg,
    fun hf hg ↦ ArrowGraph.hol_germ E.cont_tgtUp E.endpoint_images.2 z hf hg⟩

section Sections
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading NodeCharts
open Q478.Res.LiftGerm
open scoped TensorProduct
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {obs : A.N.π.An s₀ → Set (D.Domain b)}
    (H : ∀ x, Representative D b Γ hΓ obs x)

/-- Actual continuous sections over a subset of the étale base change. -/
abbrev ChartSections {m : B.R ⟶ B.U} (wm : m ≫ I.obj.π = I.arr.π) (S : Set I.arr.ratPt) :=
  {F : ↥(arrowOf A wm ⁻¹' S) → Point (patch H) (branch H) //
    Continuous F ∧ ∀ a, (F a).base = chart A m a.val}

abbrev LiftSections (k : E.T.π.An s₀ → A.N.π.An s₀) (S : Set I.arr.ratPt) :=
  {F : ↥(E.down ⁻¹' S) → Along H k // Continuous F ∧ ∀ z, (F z).val.1 = z.val}

variable {m : B.R ⟶ B.U} {k : E.T.Y ⟶ A.N.Y}
    (w : k ≫ A.q = E.d ≫ m) (wk : k ≫ A.N.π = E.T.π) (wm : m ≫ I.obj.π = I.arr.π)
    (S : Set I.arr.ratPt)

/-- Pull a genuine chart section back to the common resolution. -/
def liftSection (F : ChartSections H wm S) : E.LiftSections H (k.an wk) S := by
  let j : ↥(E.down ⁻¹' S) → ↥(arrowOf A wm ⁻¹' S) := fun z ↦
    ⟨E.toChange w wk z.val,show arrowOf A wm (E.toChange w wk z.val) ∈ S by
      rw [E.change_snd]; exact z.property⟩
  have cj : Continuous j := ((E.change_proper w wk wm).continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨fun z ↦ ⟨(z.val,F.val (j z)),(F.property.2 _).trans (E.change_fst w wk z.val)⟩,
    (continuous_subtype_val.prodMk (F.property.1.comp cj)).subtype_mk _,fun _ ↦ rfl⟩

variable {H}

theorem liftSection_bijective [Etale m]
    (cov : IsCoveringMap (Point.base : Point (patch H) (branch H) → A.N.π.An s₀)) :
    Function.Bijective (E.liftSection H w wk wm S) := by
  constructor
  · intro F G he
    apply Subtype.ext
    funext a
    obtain ⟨z,hz⟩ := E.change_surjective w wk wm a.val
    have hd : E.down z ∈ S := by
      rw [← E.change_snd w wk wm z,hz]; exact a.property
    let b : ↥(arrowOf A wm ⁻¹' S) := ⟨E.toChange w wk z,by rw [hz]; exact a.property⟩
    have eb : b = a := Subtype.ext hz
    rw [← eb]
    exact congrArg (fun L ↦ (L.val ⟨z,hd⟩).val.2) he
  · intro F
    let U := arrowOf A wm ⁻¹' S
    let i : ↥(E.toChange w wk ⁻¹' U) → ↥(E.down ⁻¹' S) := fun z ↦
      ⟨z.val,show E.down z.val ∈ S by rw [← E.change_snd w wk wm z.val]; exact z.property⟩
    have ci : Continuous i := continuous_subtype_val.subtype_mk _
    let G := fun z ↦ (F.val (i z)).val.2
    have cg : Continuous G := (continuous_subtype_val.comp (F.property.1.comp ci)).snd
    have eg (z) : (G z).base = k.an wk z.val :=
      (F.val (i z)).property.trans (congrArg (k.an wk) (F.property.2 (i z)))
    obtain ⟨L,⟨cl,el,eq⟩,_⟩ := E.change_sections w wk wm cov U G cg eg
    refine ⟨⟨L,cl,el⟩,Subtype.ext (funext fun z ↦ Subtype.ext (Prod.ext (F.property.2 z).symm ?_))⟩
    have hz : E.toChange w wk z.val ∈ U := by
      change arrowOf A wm (E.toChange w wk z.val) ∈ S
      rw [E.change_snd]; exact z.property
    exact congrFun eq ⟨z.val,hz⟩

/-- A compatible section on the source chart determines a **unique**
section on the target chart, and conversely. The input can be any collection
of original arrows, in particular a singleton or an entire exceptional set.
No choice of resolved lifts enters the equality specifying the equivalence. -/
theorem section_transport
    (cov : IsCoveringMap (Point.base : Point (patch H) (branch H) → A.N.π.An s₀))
    {e : Along H E.srcUp ≃ₜ Along H E.tgtUp} (he : ∀ x, Related H x (e x)) :
    ∃! t : ChartSections H (m := B.s) rfl S ≃ ChartSections H (m := B.t) I.compat.symm S,
      ∀ F z, Related H ((E.liftSection H E.left E.wu rfl S F).val z)
        ((E.liftSection H E.right E.wv I.compat.symm S (t F)).val z) := by
  let l := Equiv.ofBijective _ (E.liftSection_bijective E.left E.wu rfl S cov)
  let r := Equiv.ofBijective _ (E.liftSection_bijective E.right E.wv I.compat.symm S cov)
  let d : E.LiftSections H E.srcUp S ≃ E.LiftSections H E.tgtUp S :=
    { toFun := fun F ↦ ⟨e ∘ F.val,e.continuous.comp F.property.1,
        fun z ↦ (he _).1.symm.trans (F.property.2 z)⟩
      invFun := fun G ↦ ⟨e.symm ∘ G.val,e.symm.continuous.comp G.property.1,fun z ↦ by
        have h := (he (e.symm (G.val z))).1
        rw [e.apply_symm_apply] at h
        exact h.trans (G.property.2 z)⟩
      left_inv := fun F ↦ Subtype.ext (funext fun z ↦ e.symm_apply_apply (F.val z))
      right_inv := fun G ↦ Subtype.ext (funext fun z ↦ e.apply_symm_apply (G.val z)) }
  let t := (l.trans d).trans r.symm
  have ht (F) : r (t F) = d (l F) := r.apply_symm_apply _
  refine ⟨t,?_,?_⟩
  · intro F z
    change Related H ((l F).val z) ((r (t F)).val z)
    rw [ht]
    exact he _
  · intro t' h'
    apply Equiv.ext
    intro F
    apply r.injective
    rw [ht]
    exact Subtype.ext (funext fun z ↦ (h' F z).unique E.cont_srcUp E.cont_tgtUp
      E.endpoint_images.2 (he _))

/-- Restriction is literal restriction on the corresponding chart. -/
def restrictSections {S T : Set I.arr.ratPt} (h : S ⊆ T) (F : ChartSections H wm T) :
    ChartSections H wm S :=
  ⟨fun z ↦ F.val ⟨z.val,h z.property⟩,
    F.property.1.comp (continuous_subtype_val.subtype_mk _),fun _ ↦ F.property.2 _⟩

/-- Compatibility under all restrictions, not merely the existence of
unrelated bijections for the various arrow neighbourhoods. -/
theorem transport_restrict {S T : Set I.arr.ratPt} (sub : S ⊆ T)
    (cov : IsCoveringMap (Point.base : Point (patch H) (branch H) → A.N.π.An s₀))
    {t : ChartSections H (m := B.s) rfl T ≃ ChartSections H (m := B.t) I.compat.symm T}
    {s : ChartSections H (m := B.s) rfl S ≃ ChartSections H (m := B.t) I.compat.symm S}
    (ht : ∀ F z, Related H ((E.liftSection H E.left E.wu rfl T F).val z)
      ((E.liftSection H E.right E.wv I.compat.symm T (t F)).val z))
    (hs : ∀ F z, Related H ((E.liftSection H E.left E.wu rfl S F).val z)
      ((E.liftSection H E.right E.wv I.compat.symm S (s F)).val z))
    (F : ChartSections H (m := B.s) rfl T) :
    restrictSections I.compat.symm sub (t F) = s (restrictSections (m := B.s) rfl sub F) := by
  apply (E.liftSection_bijective E.right E.wv I.compat.symm S cov).1
  apply Subtype.ext
  funext z
  exact (ht F ⟨z.val,sub z.property⟩).unique E.cont_srcUp E.cont_tgtUp
    E.endpoint_images.2 (hs (restrictSections (m := B.s) rfl sub F) z)

/-- Apply directly to the witness of the original global reduction. -/
theorem global_sections {period : J.obj.ratPt → Set (D.Domain b)}
    (h : E.Global D b Γ hΓ period) :
    ∃ H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x,
      IsCoveringMap (Point.base : Point (patch H) (branch H) → A.N.π.An s₀) ∧ E.Transitions H ∧
      ∀ S : Set I.arr.ratPt,
        ∃! t : ChartSections H (m := B.s) rfl S ≃ ChartSections H (m := B.t) I.compat.symm S,
          ∀ F z, Related H ((E.liftSection H E.left E.wu rfl S F).val z)
            ((E.liftSection H E.right E.wv I.compat.symm S (t F)).val z) := by
  obtain ⟨H,hc,_,tr,e,he,_⟩ := h
  exact ⟨H,hc,tr,fun S ↦ E.section_transport S hc he⟩
end Sections
end Part.Arrows
end Positive.TheoremSix.Isolated
end
