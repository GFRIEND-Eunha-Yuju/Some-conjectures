import TheoremSixFibre
import HiggsBoundaryChoice

/-!
# §6. From the exceptional fibres to the fundamental group comparison

For a proper map with connected fibres, descend the covering of endpoint
classes by taking connected components over the fibres.  Vanishing of the
images of fibre loops makes these components into the sheets of a covering
of the base.  This gives injectivity, in the reverse direction to
`vanishing_of_injective`.  No local contractibility of the base is used.

For the projective resolution the geometric `CellCover` test alone then
supplies both fields of `ExceptionalComparison`, independently of the period.
For the arithmetic step one can use a single frame from the descended germs
and one completion per immersed window instead of the full `FibreEstimates`.
The bigness assertion on that completion remains a hypothesis.
-/

noncomputable section
open Set Topology Filter
open Q478.Res Q478.Res.Glue
namespace Positive.TheoremSix
namespace FibreStep

set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Y → X} {q : Z → Y}

/-- A point downstairs remembers a connected component over one fibre. -/
private structure Leaf (p : Y → X) (q : Z → Y) where
  base : X
  part : Set Z
  rep : ∃ z, p (q z) = base ∧ connectedComponentIn ((p ∘ q) ⁻¹' {base}) z = part

private def push (p : Y → X) (q : Z → Y) (z : Z) : Leaf p q :=
  ⟨p (q z), connectedComponentIn ((p ∘ q) ⁻¹' {p (q z)}) z, z, rfl, rfl⟩

private instance leafTopology (p : Y → X) (q : Z → Y) : TopologicalSpace (Leaf p q) :=
  TopologicalSpace.coinduced (push p q) inferInstance

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem push_surjective (p : Y → X) (q : Z → Y) : Function.Surjective (push p q) := by
  rintro ⟨x, S, z, rfl, rfl⟩
  exact ⟨z, rfl⟩

omit [TopologicalSpace X] in
/-- Inside one sheet, two points over the same base point have the same label. -/
private theorem same_leaf (hc : ∀ x, IsConnected (p ⁻¹' {x})) {T : Set Y}
    (A : C(T, Z)) (ha : ∀ t, q (A t) = t.val) (u v : T)
    (e : p u.val = p v.val) (hs : p ⁻¹' {p u.val} ⊆ T) :
    push p q (A u) = push p q (A v) := by
  let k := Set.inclusion hs
  have ck : Continuous k := (IsEmbedding.inclusion hs).continuous
  let := isConnected_iff_connectedSpace.mp (hc (p u.val))
  have h := isConnected_range (A.continuous.comp ck)
  have hu : A u ∈ range (A ∘ k) := ⟨⟨u.val,rfl⟩,rfl⟩
  have hv : A v ∈ range (A ∘ k) := ⟨⟨v.val,e.symm⟩,rfl⟩
  have sub : range (A ∘ k) ⊆ (p ∘ q) ⁻¹' {p u.val} := by
    rintro _ ⟨t,rfl⟩
    change p (q (A (k t))) = p u.val
    rw [ha]; exact t.property
  have eq := connectedComponentIn_eq (h.isPreconnected.subset_connectedComponentIn hu sub hv)
  simp only [push, ha, ← e, eq]

omit [TopologicalSpace X] in
/-- Conversely a sheet over a neighbourhood of a fibre contains the entire
component of each of its points over that fibre, by uniqueness of lifting. -/
private theorem in_sheet (hq : IsCoveringMap q) {T : Set Y} (A : C(T, Z))
    (ha : ∀ t, q (A t) = t.val) (u : T) (hs : p ⁻¹' {p u.val} ⊆ T)
    {z : Z} (e : push p q (A u) = push p q z) : ∃ t, A t = z := by
  let S := connectedComponentIn ((p ∘ q) ⁻¹' {p u.val}) (A u)
  have hz : z ∈ S := by
    have eq := congrArg Leaf.part e
    change connectedComponentIn ((p ∘ q) ⁻¹' {p (q (A u))}) (A u) = _ at eq
    rw [ha] at eq
    change z ∈ connectedComponentIn ((p ∘ q) ⁻¹' {p u.val}) (A u)
    rw [eq]
    exact mem_connectedComponentIn rfl
  have hu : A u ∈ S := mem_connectedComponentIn (show p (q (A u)) = p u.val by rw [ha])
  let k : S → T := fun a ↦ ⟨q a.val, hs (connectedComponentIn_subset ((p ∘ q) ⁻¹' {p u.val}) (A u) a.property)⟩
  have ck : Continuous k := (hq.continuous.comp continuous_subtype_val).subtype_mk _
  have ku : k ⟨A u, hu⟩ = u := Subtype.ext (ha u)
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponentIn
  have eq : A ∘ k = (Subtype.val : S → Z) := hq.eq_of_comp_eq (A.continuous.comp ck)
    continuous_subtype_val (funext fun a ↦ ha (k a)) ⟨A u,hu⟩ (congrArg A ku)
  exact ⟨k ⟨z,hz⟩, congrFun eq ⟨z,hz⟩⟩

/-- Check openness of one descended sheet in the quotient topology. The
closed quotient map is `p`, not the generally nonproper covering `q`. -/
private theorem sheet_open_iff (hp : IsQuotientMap p) (hq : IsCoveringMap q)
    {V : Set X} {T : Set Y} (ht : IsOpen T) (sub : p ⁻¹' V ⊆ T)
    (A : C(T, Z)) (ha : ∀ t, q (A t) = t.val) {W : Set X} (hw : W ⊆ V) :
    IsOpen W ↔ IsOpen (Leaf.base ⁻¹' W ∩
      (push p q ∘ A) '' ((p ∘ Subtype.val) ⁻¹' V)) := by
  let D : Set T := (p ∘ Subtype.val) ⁻¹' W
  have eq : push p q ⁻¹' (Leaf.base ⁻¹' W ∩
      (push p q ∘ A) '' ((p ∘ Subtype.val) ⁻¹' V)) = A '' D := by
    apply Subset.antisymm
    · rintro z ⟨hz,u,hu,e⟩
      change p u.val ∈ V at hu
      obtain ⟨t,rfl⟩ := in_sheet hq A ha u
        ((preimage_mono (singleton_subset_iff.mpr hu)).trans sub) e
      change p (q (A t)) ∈ W at hz
      rw [ha] at hz
      exact ⟨t,hz,rfl⟩
    · rintro _ ⟨t,ht',rfl⟩
      exact ⟨show p (q (A t)) ∈ W by rw [ha]; exact ht', t, hw ht', rfl⟩
  change IsOpen W ↔ IsOpen (push p q ⁻¹' _)
  rw [eq]
  constructor
  · intro ho
    have emb : IsOpenEmbedding (q ∘ A) := by
      rw [show q ∘ A = (Subtype.val : T → Y) from funext ha]
      exact ht.isOpenEmbedding_subtypeVal
    exact (hq.isLocalHomeomorph.isOpenEmbedding_of_comp emb A.continuous).isOpenMap _
      (ho.preimage (hp.continuous.comp continuous_subtype_val))
  · intro ho
    have h : q '' (A '' D) = p ⁻¹' W := by
      rw [image_image]
      change (q ∘ A) '' D = _
      rw [show q ∘ A = (Subtype.val : T → Y) from funext ha]
      exact (Subtype.image_preimage_coe T (p ⁻¹' W)).trans
        (inter_eq_right.mpr ((preimage_mono hw).trans sub))
    exact hp.isOpen_preimage.mp (h ▸ hq.isOpenMap _ ho)

/-- The same saturated open must work for all sheets, including the case
of an empty covering over a component disjoint from the origin. -/
private theorem descend_cover (hp : IsQuotientMap p) (hc : ∀ x, IsConnected (p ⁻¹' {x}))
    (hs : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ T : Set Y,
      IsOpen T ∧ IsConnected T ∧ p ⁻¹' V ⊆ T ∧ SplitsCovers T)
    (hq : IsCoveringMap q) :
    IsCoveringMap (Leaf.base : Leaf p q → X) ∧
      ∀ a b : Z, q a = q b → push p q a = push p q b → a = b := by
  have sep (a b : Z) (e : q a = q b) (h : push p q a = push p q b) : a = b := by
    obtain ⟨V,_,hx,T,_,_,sub,split⟩ := hs (p (q a))
    let u : T := ⟨q a,sub hx⟩
    obtain ⟨A,au,ha⟩ := split hq u a rfl
    have h' : push p q (A u) = push p q b := by rw [au]; exact h
    have hu : p u.val ∈ V := hx
    obtain ⟨t,rfl⟩ := in_sheet hq A ha u ((preimage_mono (singleton_subset_iff.mpr hu)).trans sub) h'
    have eq : u = t := Subtype.ext (e.trans (ha t))
    exact au.symm.trans (congrArg A eq)
  refine ⟨?_,sep⟩
  intro x
  obtain ⟨V,hv,hx,T,ht,ct,sub,split⟩ := hs x
  let := isConnected_iff_connectedSpace.mp ct
  let o := Classical.arbitrary T
  let I := ↥(q ⁻¹' {o.val})
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  choose A ao ha using fun i : I ↦ split hq o i.val i.property
  let U (i : I) := (push p q ∘ A i) '' ((p ∘ Subtype.val) ⁻¹' V)
  let f := (Leaf.base : Leaf p q → X)
  have proj (i : I) (t : T) : f (push p q (A i t)) = p t.val := congrArg p (ha i t)
  have uniq (i j : I) (u : T) (he : A i u = A j u) : i = j := by
    have eq := hq.eq_of_comp_eq (A i).continuous (A j).continuous
      (funext fun t ↦ (ha i t).trans (ha j t).symm) u he
    exact Subtype.ext ((ao i).symm.trans ((congrFun eq o).trans (ao j)))
  have exhaust : f ⁻¹' V ⊆ ⋃ i, U i := by
    intro l hl
    obtain ⟨z,rfl⟩ := push_surjective p q l
    let u : T := ⟨q z, sub hl⟩
    obtain ⟨B,bu,hb⟩ := split hq u z rfl
    let i : I := ⟨B o,hb o⟩
    have eq : ⇑(A i) = B := hq.eq_of_comp_eq (A i).continuous B.continuous
      (funext fun t ↦ (ha i t).trans (hb t).symm) o (ao i)
    exact mem_iUnion.mpr ⟨i,u,hl,congrArg (push p q) ((congrFun eq u).trans bu)⟩
  cases isEmpty_or_nonempty I with
  | inl empty =>
    apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
    exact .of_preimage_eq_empty _ (hv.mem_nhds hx) (eq_empty_of_subset_empty (by simpa using exhaust))
  | inr ne =>
    have inj (i : I) : InjOn f (U i) := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,_,rfl⟩ e
      change p u.val ∈ V at hu
      exact same_leaf hc (A i) (ha i) u v (((proj i u).symm.trans e).trans (proj i v))
        ((preimage_mono (singleton_subset_iff.mpr hu)).trans sub)
    have sur (i : I) : SurjOn f (U i) V := by
      intro y hy
      obtain ⟨b,rfl⟩ := hp.surjective y
      let u : T := ⟨b,sub hy⟩
      exact ⟨_, ⟨u,hy,rfl⟩, proj i u⟩
    have disj : Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
      intro i j hij
      apply disjoint_left.mpr
      rintro _ ⟨u,hu,rfl⟩ ⟨v,hv',e⟩
      have he : p u.val = p v.val := ((proj i u).symm.trans (congrArg f e.symm)).trans (proj j v)
      change p u.val ∈ V at hu
      have same := same_leaf hc (A j) (ha j) u v he ((preimage_mono (singleton_subset_iff.mpr hu)).trans sub)
      exact hij (uniq i j u (sep _ _ ((ha i u).trans (ha j u).symm) (same.trans e).symm))
    have op (i : I) {W : Set X} (hw : W ⊆ V) : IsOpen W ↔ IsOpen (f ⁻¹' W ∩ U i) :=
      sheet_open_iff hp hq ht sub (A i) (ha i) hw
    have : Nonempty (X → Leaf p q) := ⟨fun _ ↦ push p q (A (Classical.arbitrary I) o)⟩
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage (.of_trivialization
      (t := hv.trivializationDiscrete (f := f) U V op inj sur disj exhaust) hx)

/-- A projected null loop fixes the label of every lifted endpoint. -/
private theorem push_monodromy (f : C(Y, X)) (hq : IsCoveringMap q)
    (hd : IsCoveringMap (Leaf.base : Leaf f q → X)) {y : Y} (a : q ⁻¹' {y})
    (γ : FundamentalGroup Y y) (h : FundamentalGroup.map f y γ = 1) :
    push f q a.val = push f q (hq.monodromy γ.toPath a).val := by
  let g : C(Z, Leaf f q) := ⟨push f q, continuous_coinduced_rng⟩
  let b := hq.monodromy γ.toPath a
  let u : Leaf.base (p := ⇑f) (q := q) ⁻¹' {f y} := ⟨g a.val, congrArg f a.property⟩
  let v : Leaf.base (p := ⇑f) (q := q) ⁻¹' {f y} := ⟨g b.val, congrArg f b.property⟩
  have eq : hd.monodromy (γ.toPath.map f) u = v := by
    apply hd.monodromy_eq_of_map_eq ((hq.liftPathQuotient γ.toPath a).map g)
    rw [← Path.Homotopic.Quotient.map_comp]
    change (hq.liftPathQuotient γ.toPath a).map (f.comp ⟨q,hq.continuous⟩) = _
    rw [Path.Homotopic.Quotient.map_comp, hq.map_liftPathQuotient, Path.Homotopic.Quotient.map_cast]
  change γ.toPath.map f = .refl (f y) at h
  rw [h, hd.monodromy_refl] at eq
  exact congrArg Subtype.val eq

/-- One endpoint section, thickened around the compact fibre, simultaneously
trivializes all coverings on a connected neighbourhood. Dimensions of manifold
charts need not be constant on the source. -/
private theorem split_near [LocallyPathConnectedSpace Y] [T2Space Y]
    (sc : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V)
    (hp : IsProperMap p) (x : X) [LocallyPathConnectedSpace ↥(p ⁻¹' {x})]
    (hc : IsConnected (p ⁻¹' {x})) (hz : VanishingLoops (p ⁻¹' {x})) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ T : Set Y,
      IsOpen T ∧ IsConnected T ∧ p ⁻¹' V ⊆ T ∧ SplitsCovers T := by
  let K := p ⁻¹' {x}
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hc
  let : PathConnectedSpace K := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨a,ha⟩ := hz
  let i : C(K,Y) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨s,cs,es⟩ := lift_endpoints i a ha
  obtain ⟨W,hw,sub,t,ct,et,_⟩ := Positive.ResolutionGerms.extend_section
    (endpoint_covering sc (i a)).isLocalHomeomorph (hp.isCompact_preimage isCompact_singleton)
    hc.nonempty ⟨s,cs⟩ es
  let T := connectedComponentIn W a.val
  have ht : IsOpen T := hw.connectedComponentIn
  have hkt : K ⊆ T := hc.isPreconnected.subset_connectedComponentIn a.property sub
  have hct : IsConnected T := ⟨⟨a.val,hkt a.property⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨V,hv,hx,hsub⟩ := shrink_under_closed_map hp.isClosedMap ht hkt
  let : LocallyPathConnectedSpace T := ht.locallyPathConnectedSpace
  let : PathConnectedSpace T := isPathConnected_iff_pathConnectedSpace.mp
    (ht.isConnected_iff_isPathConnected.mp hct)
  refine ⟨V,hv,hx,T,ht,hct,hsub,(vanishing_iff_splits sc).mp ⟨⟨a.val,hkt a.property⟩,?_⟩⟩
  let j : C(T,Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj (z : T) : j z ∈ W := connectedComponentIn_subset W a.val z.property
  exact Endpoint.map_eq_one sc j (t ∘ j) (ct.comp_continuous j.continuous hj)
    (fun z ↦ et _ (hj z)) _

/-- Proper descent of the endpoint covering.  For connected, locally path
connected fibres, killing just the loops in individual fibres implies genuine
injectivity on the fundamental group at **every** basepoint. -/
theorem injective_of_fibre_loops [LocallyPathConnectedSpace Y] [T2Space Y]
    (sc : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V)
    (f : C(Y, X)) (hp : IsProperMap f)
    (hl : ∀ x, LocallyPathConnectedSpace ↥(f ⁻¹' {x}))
    (hc : ∀ x, IsConnected (f ⁻¹' {x})) (hz : ∀ x, VanishingLoops (f ⁻¹' {x})) (y : Y) :
    Function.Injective (FundamentalGroup.map f y) := by
  have sur : Function.Surjective f := fun x ↦ (hc x).nonempty
  have hs := fun x ↦ split_near sc hp x (hc x) (hz x)
  let q := (Endpoint.Class.dest : Endpoint.Class y → Y)
  have hq : IsCoveringMap q := endpoint_covering sc y
  obtain ⟨hd,sep⟩ := descend_cover (hp.isClosedMap.isQuotientMap hp.continuous sur) hc hs hq
  let a : q ⁻¹' {y} := ⟨⟨y,.refl y⟩,rfl⟩
  rw [injective_iff_map_eq_one]
  intro γ e
  have eq : a = hq.monodromy γ.toPath a := Subtype.ext (sep _ _
    (a.property.trans (hq.monodromy γ.toPath a).property.symm) (push_monodromy f hq hd a γ e))
  obtain ⟨δ,hδ⟩ := (Q478.Cover.BoundaryInertia.closedLift_iff hq γ a).mpr eq.symm
  have he := Endpoint.map_eq_one sc (⟨q,hq.continuous⟩ : C(Endpoint.Class y,Y)) id
    continuous_id (fun _ ↦ rfl) a.val (FundamentalGroup.fromPath δ)
  change δ.map ⟨q,hq.continuous⟩ = .refl y at he
  rw [hδ,Path.Homotopic.Quotient.cast_rfl_rfl] at he
  exact he

end FibreStep

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.ResolutionGerms Positive.ResolutionAnalytic FibreNerve

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000

section Resolution
variable {K : Type} [Field K] {X I : Scheme.{0}} {π : X ⟶ Sp K} {s : (Sp K).pt ℂ}

/-- Choose the dimension at the point, not globally on the resolution. -/
private theorem smooth_charts [Smooth π] (y : π.An s) :
    ∃ V : Set (π.An s), IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V := by
  obtain ⟨c, hy⟩ := (π.smoothAt y.val.support).hasDim_an (x := y)
  let e := c.toOpenPartialHomeomorph
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hy))
  let d := e.symm.restrOpen (Metric.ball (e y) r) Metric.isOpen_ball
  have he : d.source = Metric.ball (e y) r := inter_eq_self_of_subset_right sub
  have hs : ContractibleSpace d.source := by
    rw [he]
    exact (convex_ball (e y) r).contractibleSpace ⟨e y, Metric.mem_ball_self hr⟩
  have := d.toHomeomorphSourceTarget.contractibleSpace_iff.mp hs
  refine ⟨d.target, d.open_target, ?_, inferInstance⟩
  have hm := d.map_source (show e y ∈ d.source from he.symm ▸ Metric.mem_ball_self hr)
  change e.symm (e y) ∈ d.target at hm
  rwa [e.left_inv hy] at hm

variable [LocallyOfFiniteType π] {i : I ⟶ X} [IsOpenImmersion i]
    {u : I ⟶ Sp K} {P : Resolution.Model u} {p : P.Y ⟶ X}

/-- For the actual resolution, it suffices to test the images of loops on
exceptional fibres. The ordinary fibres are singletons. -/
theorem resolution_injective_of_fibre_loops (hp : P.Resolves i π p) (hd : DenseRange i)
    (h : ∀ x ∉ locus i π s, _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧
      VanishingLoops (p.an hp.over ⁻¹' {x})) (y : P.π.An s) :
    Function.Injective (FundamentalGroup.map
      (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s)) y) := by
  have := hp.projective
  have := IsQuasiProjective.isSeparated P.π
  let := smooth_lpc P.π s
  obtain ⟨_, _, proper, sur, inj, _⟩ := analytic_resolution hp s hd
  have all_fibres (x : π.An s) : _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧
      VanishingLoops (p.an hp.over ⁻¹' {x}) := by
    by_cases hx : x ∈ locus i π s
    · have single : (p.an hp.over ⁻¹' {x}).Subsingleton := by
        have hinj := inj.mono (preimage_mono (singleton_subset_iff.mpr hx))
        exact fun _ hu _ hv ↦ hinj hu hv (subsingleton_singleton hu hv)
      exact ⟨⟨sur x, single.isPreconnected⟩, loops_on_open hp hd hx⟩
    exact h x hx
  exact FibreStep.injective_of_fibre_loops smooth_charts
    (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s)) proper
    (resolution_fibre_lpc p hp.over) (fun x ↦ (all_fibres x).1) (fun x ↦ (all_fibres x).2) y

/-- The comparison needed by `klt_descent` is equivalent to a test on the
exceptional fibres alone. Loops need only die in the resolution itself. -/
theorem exceptionalComparison_iff_fibre_loops (hp : P.Resolves i π p) (hd : DenseRange i) :
    ExceptionalComparison i hp.over s ↔
      ∀ x ∉ locus i π s, _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧
        VanishingLoops (p.an hp.over ⁻¹' {x}) := by
  have := hp.projective
  have := IsProjective.isProper p
  constructor
  · intro cmp x hx
    obtain ⟨hc, y, hy⟩ := cmp x hx
    exact ⟨(connected_fibre_iff p hp.over x).mpr hc,
      vanishing_of_injective (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s)) y hy⟩
  · intro h x hx
    obtain ⟨hc, y, _⟩ := h x hx
    exact ⟨(connected_fibre_iff p hp.over x).mp hc, y,
      resolution_injective_of_fibre_loops hp hd h y.val⟩

/-- A purely geometric sufficient criterion. No comparison on fundamental
groups, connectedness certificate, period map or normal projection is input. -/
theorem comparison_of_cells (hp : P.Resolves i π p) (hd : DenseRange i)
    (cells : ∀ x ∉ locus i π s, CellCover (pullback.snd p x.val.hom)) :
    ExceptionalComparison i hp.over s := by
  have := hp.projective
  have := IsQuasiProjective.isSeparated P.π
  apply (exceptionalComparison_iff_fibre_loops hp hd).mpr
  intro x hx
  have c := cells x hx
  exact ⟨isConnected_iff_connectedSpace.mpr (c.intrinsic p hp.over x).connectedSpace,
    vanishing_of_cells hp.over x c⟩

end Resolution

section Windows
open Bridge434.Cech Positive.Active Positive.PathGeneration Positive.ResolutionArrows
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Twelve.PeriodFrames Q478.Hodge Positive.TransportAdapter PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.inc
  WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (Fil V)}
    {L : ∀ x : J.obj.ratPt, PathGeneration.LiftGerm (Flag M) x}

/-- Choose a frame from the *same* representatives on the original atlas,
before any model or positivity hypothesis. -/
def Represents.windowFrame (a : Represents (J := J) M period L) (I : ImmersedPatch J) :
    SelectedFrame (Marking M) V L I.f I.patch :=
  Classical.choice (I.frames (H := V) a.orbits marking_hol a.horizontal)

/-- The frame used in the estimate has the given orbit on every chart. -/
theorem Represents.windowFrame_period (a : Represents (J := J) M period L) (I : ImmersedPatch J) :
    let F := a.windowFrame I
    ∀ x y, y ∈ F.A x → M.orbit (F.q x y).fil = period (I.f.pt y) := by
  intro F x y hy
  rw [F.eq, Function.comp_apply, PathGeneration.LiftGerm.extend_eq _ (y := I.f.pt y) (F.sub x hy)]
  exact a.projects _ _

/-- Only the maximal disc-test boundary for the chosen frame is used. This
proves the finite-window estimate, not the stronger all-frames assertion. -/
theorem Represents.finite_of_big (a : Represents (J := J) M period L)
    (big : ∀ I : ImmersedPatch J, ∃ W : WindowCompletion I.patch.O,
      Big (logCanonical W.T.π ((a.windowFrame I).maxBoundary W.tori))) :
    FiniteFibreEstimates (Marking M) V J L := by
  intro I
  obtain ⟨W, hW⟩ := big I
  exact ⟨a.windowFrame I, ((a.windowFrame I).singleModel_of_maxBoundary W.tori W.dense hW).sections⟩

variable {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {m : ℕ} {e : J.reduced.obj.ratPt → Cn m}

/-- Compatibility with the original `Branch.klt` interface for callers
that already have the full estimate. -/
theorem input_of_cells (h : Original J period) (hd : DenseRange i)
    (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (cells : ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)), CellCover (pullback.snd p x.val.hom))
    (tests : SingularTests M (period ∘ J.objPoints))
    (est : FibreEstimates (Marking M) V J (chosen h
      (klt_descent hp hd (comparison_of_cells hp hd cells) h.reduction.finite hl) tests)) :
    Input J :=
  .mk h (.klt i hd hp hl (comparison_of_cells hp hd cells) tests est)

/-- Scalar removal is used only for the singular plot test. The comparison
itself comes from the scheme fibres, including nonreduced ones. -/
theorem representatives_of_cells (h : Original J period) (hd : DenseRange i)
    (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (cells : ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)), CellCover (pullback.snd p x.val.hom))
    (he : Ambient e (locus i J.reduced.obj.π (Sp.pt (.id ℂ))))
    (hn : ScalarRemovable e (locus i J.reduced.obj.π (Sp.pt (.id ℂ)))) :
    ∃ L, Represents (J := J) M period L := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact representatives h (klt_descent hp hd (comparison_of_cells hp hd cells) h.reduction.finite hl)
    (tests_of_removable he (analytic_resolution hp (Sp.pt (.id ℂ)) hd).2.1 hn)

/-- The normalized arithmetic step without an external comparison or an
all-frames `FibreEstimates`. This does not infer the cell condition from klt,
or bigness from horizontality. -/
theorem normalStep_of_cells {S : Scheme.{0}} [S.IsSeparated] {D : Atlas S} [GroupoidLaws D]
    [IsAffine D.U] {σ : Sp ℂ ⟶ S} (A : RelativeScalarAtlas D σ J)
    (h : Original J period) (hd : DenseRange i) (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (cells : ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)), CellCover (pullback.snd p x.val.hom))
    (he : Ambient e (locus i J.reduced.obj.π (Sp.pt (.id ℂ))))
    (hn : ScalarRemovable e (locus i J.reduced.obj.π (Sp.pt (.id ℂ))))
    (big : let a := (representatives_of_cells h hd hp hl cells he hn).choose_spec
           ∀ I : ImmersedPatch J, ∃ W : WindowCompletion I.patch.O,
             Big (logCanonical W.T.π ((a.windowFrame I).maxBoundary W.tori))) :
    PlaceFiber.NormalStepAt D σ := by
  have a := (representatives_of_cells h hd hp hl cells he hn).choose_spec
  exact normalStep_of_finite_relative A (a.finite_of_big big)

end Windows
end Positive.TheoremSix

#print axioms Positive.TheoremSix.FibreStep.injective_of_fibre_loops
#print axioms Positive.TheoremSix.resolution_injective_of_fibre_loops
#print axioms Positive.TheoremSix.exceptionalComparison_iff_fibre_loops
#print axioms Positive.TheoremSix.comparison_of_cells
#print axioms Positive.TheoremSix.Represents.windowFrame
#print axioms Positive.TheoremSix.Represents.windowFrame_period
#print axioms Positive.TheoremSix.Represents.finite_of_big
#print axioms Positive.TheoremSix.input_of_cells
#print axioms Positive.TheoremSix.representatives_of_cells
#print axioms Positive.TheoremSix.normalStep_of_cells
