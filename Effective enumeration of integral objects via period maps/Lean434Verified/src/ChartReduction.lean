import ChartStep

/-! # §§4.1–4.2. Recover the chart hypotheses from a dense coarse window.

A saturated clopen on the atlas restricts to a clopen on the coarse open.
Density of the union of orbits meeting the window suffices for the converse
propagation to the full atlas. The atlas itself need not be connected.
For local period lifts we continue a single translate from a nonempty open
piece of each local arrow chart. This recovers all orbit equalities from a
coarse orbit map on the dense window, including arrows outside the window.
-/

noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Hodge Q478.Twelve.PeriodFrames
open Positive Positive.PathGeneration Positive.TransportAdapter
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

namespace Positive.PathGeneration.Window
variable {X R U V : Type} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace V]
    {s t : R → X} (B : Window s t U V)

/-- Only density up to arrows is needed, even when a window misses entire sheets. -/
theorem saturatedConnected_of_dense_orbits [PreconnectedSpace V]
    (hd : Dense {x | ∃ u r, s r = B.obj u ∧ t r = x}) : SaturatedConnected s t := by
  intro A hA inv ne
  let C := B.base '' (B.obj ⁻¹' A)
  have pre : B.base ⁻¹' C = B.obj ⁻¹' A := by
    ext u
    constructor
    · rintro ⟨v,hv,he⟩
      obtain ⟨r,hs,ht⟩ := B.overlap v u he
      have h := inv r
      rw [hs,ht] at h
      exact h.mp hv
    · exact fun hu ↦ ⟨u,hu,rfl⟩
  have quot := B.etale.isOpenMap.isQuotientMap B.etale.continuous B.onto
  have cl : IsClopen C := quot.isClopen_preimage.mp (pre.symm ▸ hA.preimage B.cont)
  have move (u : U) (r : R) (hs : s r = B.obj u) : B.base u ∈ C ↔ t r ∈ A := by
    change u ∈ B.base ⁻¹' C ↔ _
    rw [pre,mem_preimage,← hs]
    exact inv r
  obtain ⟨_,ha,u,r,hs,rfl⟩ := hd.inter_open_nonempty A hA.isOpen ne
  have allC := cl.eq_univ ⟨B.base u,(move u r hs).mpr ha⟩
  apply eq_univ_of_univ_subset
  intro x _
  refine closure_minimal ?_ hA.isClosed (hd x)
  rintro _ ⟨v,b,hb,rfl⟩
  exact (move v b hb).mp (allC.symm ▸ mem_univ _)

/-- A dominant map of test schemes factoring pointwise through the window
suffices. Connectedness is required only on the algebraic coarse base. -/
theorem saturatedConnected_of_dominant {S : Scheme.{0}} {D : Atlas S} {J : ComplexAtlas D}
    {T O : SchFT ℂ} [ConnectedSpace O.X] (W : Window J.source J.target U O.ratPt)
    (j : T ⟶ J.obj) (hd : DenseRange j.hom)
    (h : ∀ x : T.ratPt, ∃ u, W.obj u = j.pt x) : SaturatedConnected J.source J.target := by
  have := ret_ratPt_connected O
  apply W.saturatedConnected_of_dense_orbits
  refine Dense.mono ?_ (j.denseRange_complex_pt (Sp.pt (RingHom.id ℂ)) hd)
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := h x
  exact ⟨u,J.identityPt (j.pt x),(J.es _).trans hu.symm,J.et _⟩

/-- An open window respecting arrows needs only pointwise simultaneous lifts.
On a sheet where `base` is injective, `obj` is an open embedding. A local
inverse there automatically preserves the prescribed coarse coordinate. -/
theorem locallyLifts_iff_pointwise (op : IsOpenMap B.obj) (respect : B.RespectsArrows)
    {T : Type} [TopologicalSpace T] {d : T → X} (hd : Continuous d) (g : T → V) :
    B.LocallyLifts d g ↔ ∀ x, ∃ u, B.obj u = d x ∧ B.base u = g x := by
  constructor
  · intro h x
    obtain ⟨A,hA,l,_,e⟩ := h x
    obtain ⟨hb,ho⟩ := e ⟨x,mem_of_mem_nhds hA⟩
    exact ⟨_,ho,hb⟩
  intro points x
  have agree (u v : U) (he : B.obj u = B.obj v) : B.base u = B.base v := by
    obtain ⟨r,hs,ht⟩ := B.overlap u u rfl
    exact respect u v r hs (ht.trans he)
  obtain ⟨u,hu,_⟩ := points x
  obtain ⟨A,hA,mem,inj⟩ := B.etale.isLocallyInjective u
  let j : A → X := fun a ↦ B.obj a.val
  have emb : IsOpenEmbedding j := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (B.cont.comp continuous_subtype_val)
    (fun a b e ↦ Subtype.ext (inj a.property b.property (agree _ _ e))) (op.domRestrict hA)
  let M := d ⁻¹' Set.range j
  have hm : M ∈ 𝓝 x := (emb.isOpen_range.preimage hd).mem_nhds ⟨⟨u,mem⟩,hu⟩
  have pick (y : M) : ∃ a : A, j a = d y.val := y.property
  choose l hl using pick
  have cont : Continuous l := emb.isInducing.continuous_iff.mpr (by
    rw [show j ∘ l = d ∘ Subtype.val from funext hl]
    exact hd.comp continuous_subtype_val)
  refine ⟨M,hm,fun y ↦ (l y).val,continuous_subtype_val.comp cont,fun y ↦ ?_⟩
  obtain ⟨v,hv,hb⟩ := points y.val
  exact ⟨(agree _ v ((hl y).trans hv.symm)).trans hb,hl y⟩

end Positive.PathGeneration.Window

#print axioms Positive.PathGeneration.Window.locallyLifts_iff_pointwise
#print axioms Positive.PathGeneration.Window.saturatedConnected_of_dense_orbits
#print axioms Positive.PathGeneration.Window.saturatedConnected_of_dominant

namespace Positive.PathGeneration.ComplexAtlas
open Filter OAI.NumberTheory.Transcendence.Geo

/-- Apply Baire on an open piece, then continue one translate to the full chart. -/
private theorem change_from_open {X G P : Type} [TopologicalSpace X] [BaireSpace X]
    [Countable G] [TopologicalSpace P] [T2Space P] {f : G → X → P} {q : X → P}
    (hf : ∀ g, Continuous (f g)) (hq : Continuous q) {V : Set X} (ho : IsOpen V)
    (hne : V.Nonempty) (orb : ∀ x ∈ V, ∃ g, f g x = q x)
    (ext : ∀ g U, IsOpen U → Set.Nonempty U → EqOn (f g) q U → f g = q) :
    ∃ g, f g = q := by
  have : BaireSpace V := ho.baireSpace
  have : Nonempty V := hne.to_subtype
  obtain ⟨g,U,hU,ne,e⟩ := exists_open_change
    (source := fun g ↦ f g ∘ (Subtype.val : V → X)) (target := q ∘ Subtype.val)
    (fun g ↦ (hf g).comp continuous_subtype_val) (hq.comp continuous_subtype_val)
    (fun x ↦ orb x.val x.property)
  refine ⟨g,ext g _ (ho.isOpenMap_subtype_val _ hU) (ne.image _) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact e hx

variable {S : Scheme.{0}} {D : Atlas S} (J : ComplexAtlas D)
    {I G P : Type} [Group G] [MulAction G P]
    {O : I → Set J.obj.ratPt} {f : I → J.obj.ratPt → P}

/-- The orbit comparison only needs to be known on a dense open of arrows.
Use a connected chart of the source, as in `charts_of_orbit`. The local inverse
meets the good open since its composite with the source is the identity near `r`.
No separatedness of the orbit quotient is used. -/
theorem orbit_of_dense_open [IsAffine D.U] [Countable G] [TopologicalSpace P] [Plots P]
    [T2Space P] (hz : LocallyHolSeparated P)
    (hn : ∀ x : D.U, IsDomain (D.U.Os x) ∧ IsIntegrallyClosed (D.U.Os x))
    (ho : ∀ i, IsOpen (O i)) (hs : ∀ (g : G) (z : P), HolAt (fun d : P ↦ g • d) z)
    (hh : ∀ i, ∀ y, HolAt ((O i).domRestrict (f i)) y)
    {C : Set J.arr.ratPt} (hc : IsOpen C) (hd : Dense C)
    (orb : ∀ i j r, r ∈ C → J.source r ∈ O i → J.target r ∈ O j →
      ∃ g : G, g • f i (J.source r) = f j (J.target r)) :
    ∀ i j r, J.source r ∈ O i → J.target r ∈ O j →
      ∃ g : G, g • f i (J.source r) = f j (J.target r) := by
  have : IsSFT J.obj.π := J.objFT
  have : IsQuasiProjective J.obj.π := IsQuasiProjective.of_affine J.obj.π
  have src : IsLocalHomeomorph J.source := HolIsoAt.isLocalHomeomorph J.src.holIsoAt_pt
  have tgt : IsLocalHomeomorph J.target := HolIsoAt.isLocalHomeomorph J.tgt.holIsoAt_pt
  intro i j r hi hj
  obtain ⟨l,hl,hl₁,hl₂⟩ := (J.src.holIsoAt_pt r).exists_inverse
  have htl : ∀ᶠ y in 𝓝 (J.source r), J.target (l y) ∈ O j := by
    apply (tgt.continuous.continuousAt.comp hl.continuousAt).eventually
    have he : l (J.source r) = r := hl₁.self_of_nhds
    exact (ho j).mem_nhds (by simpa only [Function.comp_apply,he] using hj)
  have hsub : {y | y ∈ O i ∧ J.target (l y) ∈ O j ∧ HolAt l y ∧ J.source (l y) = y} ∈
      𝓝 (J.source r) :=
    inter_mem ((ho i).mem_nhds hi) (htl.and (hl.eventually.and hl₂))
  have := ret_ratPt_locallyPathConnected J.obj
  obtain ⟨B,⟨hB,hr,hcon⟩,h⟩ :=
    (LocallyConnectedSpace.open_connected_basis (J.source r)).mem_iff.mp hsub
  let p : B → O i := fun y ↦ ⟨y.val,(h y.property).1⟩
  let q : B → O j := fun y ↦ ⟨J.target (l y.val),(h y.property).2.1⟩
  have hp : ∀ y, HolAt p y := fun _ ↦ regAt_subtype.mpr regAt_subtype_val
  have hq : ∀ y, HolAt q y := fun y ↦ regAt_subtype.mpr
    ((J.tgt.regAt_pt _).comp ((h y.property).2.2.1.comp regAt_subtype_val))
  let V : Set B := {y | l y.val ∈ C}
  have cl : Continuous (fun y : B ↦ l y.val) := continuous_iff_continuousAt.mpr fun y ↦
    ((h y.property).2.2.1.continuousAt.comp continuous_subtype_val.continuousAt)
  have hv : IsOpen V := hc.preimage cl
  have ne : V.Nonempty := by
    obtain ⟨a,hac,ha,ea⟩ := hd.inter_nhds_nonempty
      (inter_mem ((hB.preimage src.continuous).mem_nhds hr) hl₁)
    change l (J.source a) = a at ea
    exact ⟨⟨J.source a,ha⟩,show l (J.source a) ∈ C from ea.symm ▸ hac⟩
  have horb (y : B) (hy : y ∈ V) : ∃ g : G, g • f i (p y).val = f j (q y).val := by
    have hy' := h y.property
    have h' := orb i j (l y.val) hy (by rw [hy'.2.2.2]; exact hy'.1) hy'.2.1
    rw [hy'.2.2.2] at h'
    exact h'
  have := ret_ratPt_compact_local J.obj
  have : BaireSpace B := hB.baireSpace
  obtain ⟨g,hg⟩ := change_from_open
    (f := fun g : G ↦ fun y ↦ g • f i (p y).val) (q := fun y ↦ f j (q y).val)
    (fun g ↦ continuous_iff_continuousAt.mpr fun y ↦
      ((hs g _).comp ((hh i _).comp (hp y))).continuousAt)
    (continuous_iff_continuousAt.mpr fun y ↦ ((hh j _).comp (hq y)).continuousAt) hv ne horb
    (ret_period_extend_general (f := (O i).domRestrict (f i)) (t := (O j).domRestrict (f j))
      (p := p) (q := q) J.obj hn hz hB hcon hs (hh i) (hh j) hp hq)
  have he : g • f i (J.source r) = f j (J.target (l (J.source r))) := congrFun hg ⟨_,hr⟩
  rw [show l (J.source r) = r from hl₁.self_of_nhds] at he
  exact ⟨g,he⟩

/-- A single map to the set of orbits on the coarse open suffices. Only its
values there are used. In particular no map into a quotient is extended by continuity. -/
theorem orbit_of_coarse_window [IsAffine D.U] [Countable G] [TopologicalSpace P] [Plots P]
    [T2Space P] (hz : LocallyHolSeparated P)
    (hn : ∀ x : D.U, IsDomain (D.U.Os x) ∧ IsIntegrallyClosed (D.U.Os x))
    (ho : ∀ i, IsOpen (O i)) (hs : ∀ (g : G) (z : P), HolAt (fun d : P ↦ g • d) z)
    (hh : ∀ i, ∀ y, HolAt ((O i).domRestrict (f i)) y)
    {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (W : Window J.source J.target U V)
    (op : IsOpenMap W.obj) (respect : W.RespectsArrows) (hd : DenseRange W.obj)
    (φ : V → Quotient (MulAction.orbitRel G P))
    (lift : ∀ i x, W.obj x ∈ O i → Quotient.mk _ (f i (W.obj x)) = φ (W.base x)) :
    ∀ i j r, J.source r ∈ O i → J.target r ∈ O j →
      ∃ g : G, g • f i (J.source r) = f j (J.target r) := by
  have src : IsLocalHomeomorph J.source := HolIsoAt.isLocalHomeomorph J.src.holIsoAt_pt
  have tgt : IsLocalHomeomorph J.target := HolIsoAt.isLocalHomeomorph J.tgt.holIsoAt_pt
  have ds : Dense (J.source ⁻¹' range W.obj) := Dense.preimage hd src.isOpenMap
  have dt : Dense (J.target ⁻¹' range W.obj) := Dense.preimage hd tgt.isOpenMap
  have os := op.isOpen_range.preimage src.continuous
  have ot := op.isOpen_range.preimage tgt.continuous
  apply J.orbit_of_dense_open hz hn ho hs hh (os.inter ot) (ds.inter_of_isOpen_left dt os)
  rintro i j r ⟨⟨u,hu⟩,⟨v,hv⟩⟩ hi hj
  have eq := respect u v r hu.symm hv.symm
  rw [← hu] at hi
  rw [← hv] at hj
  rw [← hu,← hv,← MulAction.mem_orbit_iff,← MulAction.orbitRel_apply,← Quotient.eq]
  rw [lift j v hj,lift i u hi,eq]

attribute [local instance] discreteGL discreteGL_spec

/-- Starting with one holomorphic germ per atlas point, choose connected charts
and descend their actual frame covering. Agreement with the coarse period map
is local at the centre of each germ and is tested only inside the window. -/
theorem originalDescent_of_coarse_germs [IsAffine D.U] [Countable G] [TopologicalSpace P]
    [Plots P] [T2Space P] (hz : LocallyHolSeparated P)
    (hn : ∀ x : D.U, IsDomain (D.U.Os x) ∧ IsIntegrallyClosed (D.U.Os x))
    (hs : ∀ (g : G) (z : P), HolAt (fun d : P ↦ g • d) z)
    {U V : Type} [TopologicalSpace U] [TopologicalSpace V] [ConnectedSpace V]
    (W : Window J.source J.target U V) (op : IsOpenMap W.obj) (respect : W.RespectsArrows)
    (hd : DenseRange W.obj) (φ : V → Quotient (MulAction.orbitRel G P))
    (q : J.obj.ratPt → J.obj.ratPt → P) (hq : ∀ x, HolAt (q x) x)
    (lift : ∀ x, ∀ᶠ y in 𝓝 x, ∀ u, W.obj u = y → Quotient.mk _ (q x y) = φ (W.base u))
    (E : Type) [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E] :
    ∃ (A : J.obj.ratPt → Set J.obj.ratPt) (i₀ : J.obj.ratPt)
      (C : FrameCover G E (Active.Commutant (J := J) G E A q i₀) A q
        J.source J.target J.identityPt J.composition),
      (∀ x, x ∈ A x ∧ IsOpen (A x) ∧ IsConnected (A x)) ∧ W.TrivialInertia C.Z.proj C.act ∧
      ∃ (Y : Type) (_ : TopologicalSpace Y) (v : Y → V),
        IsCoveringMap v ∧ Nonempty (W.Comparison C.Z.proj C.act v) := by
  have : IsSFT J.obj.π := J.objFT
  have : IsQuasiProjective J.obj.π := IsQuasiProjective.of_affine J.obj.π
  have := ret_ratPt_locallyPathConnected J.obj
  have neighborhoods (x : J.obj.ratPt) :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp ((hq x).eventually.and (lift x))
  choose A hA hsub using neighborhoods
  have ho (i) : IsOpen (A i) := (hA i).1
  have hc (i) : IsConnected (A i) := (hA i).2.2
  have mem (i) : i ∈ A i := (hA i).2.1
  have hh (i) (y : A i) : HolAt ((A i).domRestrict (q i)) y :=
    ((hsub i y.property).1.comp regAt_subtype_val)
  have orb := J.orbit_of_coarse_window hz hn ho hs hh W op respect hd φ
    (fun i u h ↦ (hsub i h).2 u rfl)
  have sat : SaturatedConnected J.source J.target := by
    apply W.saturatedConnected_of_dense_orbits
    refine Dense.mono ?_ hd
    rintro _ ⟨u,rfl⟩
    exact ⟨u,J.identityPt _,J.es _,J.et _⟩
  obtain ⟨u,_⟩ := W.onto (Classical.arbitrary V)
  obtain ⟨C,Y,tY,v,hv,cmp⟩ := J.originalDescent_of_orbit (E := E) hz hn ho hc
    (fun x ↦ ⟨x,mem x⟩) hs hh orb sat (W.obj u) W op respect
  exact ⟨A,W.obj u,C,fun x ↦ ⟨mem x,ho x,hc x⟩,C.trivialInertia W op respect,Y,tY,v,hv,cmp⟩

end Positive.PathGeneration.ComplexAtlas

namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {S S' : Scheme.{0}} {D : Atlas S} {R : Atlas S'}
    {W N O T : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}

/-- The algebraic test scheme need not be a subatlas. Its combined map to the
atlas and coarse space need only lift pointwise, and its atlas image be dense. -/
theorem ChartData.of_window_points (J : ComplexAtlas R) [IsAffine R.U]
    (hn : ∀ z : R.U, IsDomain (R.U.Os z) ∧ IsIntegrallyClosed (R.U.Os z))
    [IrreducibleSpace O.X] [Smooth O.π] [IsQuasiProjective O.π]
    (hd : 0 < topologicalKrullDim O.X)
    (u : T ⟶ N) (g : T ⟶ O) [IsOpenImmersion u.hom] [Surjective g.hom]
    (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
    (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom) (d : N ⟶ J.obj)
    (dense : DenseRange (u ≫ d).hom) {X : Type} [TopologicalSpace X]
    (B : Window J.source J.target X O.ratPt) (op : IsOpenMap B.obj) (respect : B.RespectsArrows)
    (pts : ∀ x : T.ratPt, ∃ y, B.obj y = (u ≫ d).pt x ∧ B.base y = g.pt x)
    {I G P V : Type} [Group G] [Countable G] [MulAction G P]
    [TopologicalSpace P] [Plots P] [T2Space P] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (A : I → Set J.obj.ratPt) (q : I → J.obj.ratPt → P) (i₀ : I)
    (hz : LocallyHolSeparated P) (ho : ∀ i, IsOpen (A i)) (hconn : ∀ i, IsConnected (A i))
    (hA : ∀ x, ∃ i, x ∈ A i) (hs : ∀ (k : G) (z : P), HolAt (fun y : P ↦ k • y) z)
    (hh : ∀ i, ∀ y, HolAt ((A i).domRestrict (q i)) y)
    (φ : O.ratPt → Quotient (MulAction.orbitRel G P))
    (lift : ∀ i y, B.obj y ∈ A i → Quotient.mk _ (q i (B.obj y)) = φ (B.base y))
    (bound : ∀ C : FrameCover G V (Commutant (J := J) G V A q i₀) A q
      J.source J.target J.identityPt J.composition,
      GradedBound B C.covering C.laws) : ChartData D p a U := by
  have sat := B.saturatedConnected_of_dominant (u ≫ d) dense (fun x ↦
    (pts x).imp fun _ h ↦ h.1)
  have den : DenseRange B.obj := by
    refine Dense.mono ?_ ((u ≫ d).denseRange_complex_pt (Sp.pt (RingHom.id ℂ)) dense)
    rintro _ ⟨x,rfl⟩
    exact (pts x).imp fun _ h ↦ h.1
  have loc : B.LocallyLifts (d.pt ∘ u.pt) g.pt := by
    apply (B.locallyLifts_iff_pointwise op respect
      ((d.continuous_pt _).comp (u.continuous_pt _)) g.pt).mpr
    intro x
    obtain ⟨y,hy,hb⟩ := pts x
    refine ⟨y,hy.trans ?_,hb⟩
    exact Subtype.ext (Scheme.pt.ext (Category.assoc x.val.hom u.hom d.hom).symm)
  have orb := J.orbit_of_coarse_window hz hn ho hs hh B op respect den φ lift
  exact ChartData.of_orbit J hn sat hd u g hu ha d B loc op respect A q i₀ hz ho hconn hA hs hh
    orb bound

/-- Dense open subatlas version of `ChartData.of_orbit`. The coarse map on this
open is surjective étale and the arrow map covers the double overlap. The only
period comparison is with the orbit map on this coarse open. The graded bound
is requested for the specific window constructed by `window_of_open`. -/
theorem ChartData.of_dense_coarse (J : ComplexAtlas R) [IsAffine R.U]
    (hn : ∀ z : R.U, IsDomain (R.U.Os z) ∧ IsIntegrallyClosed (R.U.Os z))
    [IrreducibleSpace O.X] [Smooth O.π] [IsQuasiProjective O.π]
    (hd : 0 < topologicalKrullDim O.X)
    (u : T ⟶ N) (g : T ⟶ O) [IsOpenImmersion u.hom] [Surjective g.hom] [Etale g.hom]
    (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
    (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom) (d : N ⟶ J.obj)
    [IsOpenImmersion (u ≫ d).hom] (dense : DenseRange (u ≫ d).hom)
    (b : pullback R.t (u ≫ d).hom ⟶ T.X)
    (bg : b ≫ g.hom = pullback.snd R.t (u ≫ d).hom ≫ g.hom)
    (bj : b ≫ (u ≫ d).hom = pullback.fst R.t (u ≫ d).hom ≫ R.s)
    (sur : Surjective (pullback.lift b (pullback.snd R.t (u ≫ d).hom) bg))
    {I G P V : Type} [Group G] [Countable G] [MulAction G P]
    [TopologicalSpace P] [Plots P] [T2Space P] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (A : I → Set J.obj.ratPt) (q : I → J.obj.ratPt → P) (i₀ : I)
    (hz : LocallyHolSeparated P) (ho : ∀ i, IsOpen (A i)) (hconn : ∀ i, IsConnected (A i))
    (hA : ∀ x, ∃ i, x ∈ A i) (hs : ∀ (k : G) (z : P), HolAt (fun y : P ↦ k • y) z)
    (hh : ∀ i, ∀ y, HolAt ((A i).domRestrict (q i)) y)
    (φ : O.ratPt → Quotient (MulAction.orbitRel G P))
    (lift : ∀ i (x : T.ratPt), (u ≫ d).pt x ∈ A i →
      Quotient.mk _ (q i ((u ≫ d).pt x)) = φ (g.pt x))
    (bound : ∀ C : FrameCover G V (Commutant (J := J) G V A q i₀) A q
      J.source J.target J.identityPt J.composition,
      GradedBound (J.window_of_open (u ≫ d) g b bg bj sur).choose C.covering C.laws) :
    ChartData D p a U := by
  let B := (J.window_of_open (u ≫ d) g b bg bj sur).choose
  obtain ⟨obj,base,op,respect⟩ := (J.window_of_open (u ≫ d) g b bg bj sur).choose_spec
  have hob : B.obj = (u ≫ d).pt := obj
  have hba : B.base = g.pt := base
  have pts (x : T.ratPt) : ∃ y, B.obj y = (u ≫ d).pt x ∧ B.base y = g.pt x :=
    ⟨x,congrFun hob x,congrFun hba x⟩
  exact ChartData.of_window_points J hn hd u g hu ha d dense B op respect pts A q i₀ hz ho hconn
    hA hs hh φ (by rw [hob,hba]; exact lift) bound

end Positive.Active

#print axioms Positive.PathGeneration.ComplexAtlas.orbit_of_dense_open
#print axioms Positive.PathGeneration.ComplexAtlas.orbit_of_coarse_window
#print axioms Positive.PathGeneration.ComplexAtlas.originalDescent_of_coarse_germs
#print axioms Positive.Active.ChartData.of_window_points
#print axioms Positive.Active.ChartData.of_dense_coarse
end
