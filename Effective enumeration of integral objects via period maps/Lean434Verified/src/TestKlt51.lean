import TestKlt50Change

/-! # One fibre on one étale sheet

A proper common model need not lift paths in the exceptional fibre.  Use a
single analytic sheet at the chosen point, and lift paths up to homotopy
through the good locus there.  Null homotopies only need to exist in the
*whole* common model.  No Hausdorff hypothesis on either base is needed.
-/
noncomputable section
open Set Topology Filter Q478.Res Q478.Res.Glue
open OAI.NumberTheory.Transcendence
open private ker_back from SixKltTopology
open private FibreStep.split_near from SixFibreStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Positive.TheoremSix.Comparison51
variable {X Y A Z B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace B]

/-- The image of this fibre is the whole fibre on the prescribed model,
not just a connected subset of it. Separate a missing point from the
compact image and shrink the neighbourhood on the other base. -/
private theorem fibre_image [T2Space Y] (f : C(Y,X)) (a : C(A,X)) (e : C(Z,Y)) (g : C(Z,A))
    (fac : ∀ z, f (e z) = a (g z)) (ha : IsOpenMap a) (pr : IsProperMap g)
    {R : Set X} (den : Dense (f ⁻¹' R)) (inj : InjOn f (f ⁻¹' R))
    (sur : ∀ v, a v ∈ R → (g ⁻¹' {v}).Nonempty) (u : A) :
    e '' (g ⁻¹' {u}) = f ⁻¹' {a u} := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (fac z).trans (congrArg a (show g z = u from hz))
  intro hy
  by_contra miss
  obtain ⟨U,V,oU,oV,hU,hV,sep⟩ :=
    ((pr.isCompact_preimage isCompact_singleton).image e.continuous).separation_of_notMem miss
  obtain ⟨W,ow,uw,sub⟩ := shrink_under_closed_map pr.isClosedMap (oU.preimage e.continuous)
    (fun z hz ↦ hU ⟨z,hz,rfl⟩)
  obtain ⟨w,⟨hw,v,hv,eq⟩,hr⟩ := den.inter_open_nonempty _
    (oV.inter ((ha W ow).preimage f.continuous)) ⟨y,hV,u,uw,(show f y = a u from hy).symm⟩
  have h : a v ∈ R := eq.symm ▸ (show f w ∈ R from hr)
  obtain ⟨z,hz⟩ := sur v h
  have fe : f (e z) = f w := by rw [fac,show g z = v from hz,eq]
  have ew := inj (show f (e z) ∈ R from fe.symm ▸ (show f w ∈ R from hr)) hr fe
  exact disjoint_left.mp sep (show e z ∈ U from sub (show g z ∈ W from
    (show g z = v from hz).symm ▸ hv)) (ew.symm ▸ hw)

/-- If the loops from the dense parametrization die under `j`, then every
loop dies under `j`, even if its basepoint is off that parametrization. -/
private theorem kill_dense [LocallyPathConnectedSpace Y] (j : C(Y,X)) (k : C(Z,Y))
    (den : DenseRange k)
    (small : ∀ a, ∃ V ∈ 𝓝 a, IsSimplyConnected V ∧ IsPathConnected (k ⁻¹' V))
    (kill : ∀ z γ, FundamentalGroup.map (j.comp k) z γ = 1)
    (y : Y) (γ : FundamentalGroup Y y) : FundamentalGroup.map j y γ = 1 := by
  obtain ⟨z,hz⟩ := den.mem_nhds (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y)))
  obtain ⟨p⟩ := ((isOpen_connectedComponent.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponent (x := y))).joinedIn y mem_connectedComponent (k z) hz).joined
  obtain ⟨ν,rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.surjective γ
  refine ker_back j p ν ?_
  obtain ⟨δ,hδ⟩ := Curves.paths_surjective_locus k den small z z ν.toPath
  change ν.toPath.map j = .refl (j (k z))
  rw [← hδ,← Path.Homotopic.Quotient.map_comp]
  exact kill z (FundamentalGroup.fromPath δ)

/-- Work above the image of one small sheet `S`. For a punctured chart the
full preimage on the sheet is the inverse image under `g` of a connected
set on the other base. Only fibres over the good locus enter this step. -/
private theorem sheet [LocallyPathConnectedSpace Y] [LocallyPathConnectedSpace Z]
    (f : C(Y,X)) (a : C(A,X)) (e : C(Z,Y)) (g : C(Z,A))
    (fac : ∀ z, f (e z) = a (g z)) (ha : IsLocalHomeomorph a) (pr : IsProperMap g)
    {R : Set X} (op : IsOpen R) (den : Dense (f ⁻¹' R)) (inj : InjOn f (f ⁻¹' R))
    (chart : ∀ y {N : Set Y}, N ∈ 𝓝 y → ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ N ∧
      IsSimplyConnected V ∧ IsConnected (V ∩ f ⁻¹' R))
    (good : ∀ v, a v ∈ R → IsConnected (g ⁻¹' {v})) (u : A)
    {W : Set A} (ow : IsOpen W) (uw : u ∈ W)
    (kill : ∀ {D : Type} [TopologicalSpace D] (l : C(D,Z)), (∀ d, g (l d) ∈ W) →
      ∀ d γ, FundamentalGroup.map l d γ = 1)
    (hne : (f ⁻¹' {a u}).Nonempty) : VanishingLoops (f ⁻¹' {a u}) := by
  obtain ⟨m,hu,hm⟩ := ha u
  let S := W ∩ m.source
  have os : IsOpen S := ow.inter m.open_source
  have inv (v : A) (hv : v ∈ S) : m.symm (a v) = v := by rw [hm,m.left_inv hv.2]
  let N := f ⁻¹' (a '' S)
  let T := g ⁻¹' (S ∩ a ⁻¹' R)
  have onb : IsOpen N := (ha.isOpenMap S os).preimage f.continuous
  have ot : IsOpen T := (os.inter (op.preimage a.continuous)).preimage g.continuous
  have := ot.locallyPathConnectedSpace
  have := onb.locallyPathConnectedSpace
  let j : C(N,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  let l : C(T,Z) := ⟨Subtype.val,continuous_subtype_val⟩
  let k : C(T,N) := ⟨fun t ↦ ⟨e t.val,g t.val,t.property.1,(fac t.val).symm⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have dk : DenseRange k := by
    apply (den.preimage onb.isOpenMap_subtype_val).mono
    intro y hy
    obtain ⟨v,hv,eq⟩ := y.property
    have hr : a v ∈ R := eq.symm ▸ (show f y.val ∈ R from hy)
    obtain ⟨z,hz⟩ := (good v hr).nonempty
    have gz : g z = v := hz
    have fe : f (e z) = f y.val := by rw [fac,gz,eq]
    exact ⟨⟨z,show g z ∈ S ∩ a ⁻¹' R from gz.symm ▸ (show v ∈ S ∩ a ⁻¹' R from ⟨hv,hr⟩)⟩,
      Subtype.ext (inj (show f (e z) ∈ R from fe.symm ▸ (show f y.val ∈ R from hy)) hy fe)⟩
  have small (y : N) : ∃ V ∈ 𝓝 y, IsSimplyConnected V ∧ IsPathConnected (k ⁻¹' V) := by
    obtain ⟨V,o,hy,hn,sc,c⟩ := chart y (onb.mem_nhds y.property)
    have ov := o.preimage j.continuous
    refine ⟨j ⁻¹' V,ov.mem_nhds hy,onb.isOpenEmbedding_subtypeVal.isEmbedding.isSimplyConnected_image.mp ?_,
      (ov.preimage k.continuous).isConnected_iff_isPathConnected.mp ?_⟩
    · change IsSimplyConnected (j '' (j ⁻¹' V))
      rw [image_preimage_eq_inter_range,show range j = N from Subtype.range_coe,inter_eq_self_of_subset_left hn]
      exact sc
    let D := m.symm '' (f '' (V ∩ f ⁻¹' R))
    have mem (v : Y) (h : v ∈ V) : f v ∈ m.target := by
      obtain ⟨w,hw,eq⟩ := hn h
      rw [← eq,hm]
      exact m.map_source hw.2
    have dc : IsConnected D := (c.image f f.continuous.continuousOn).image m.symm
      (m.continuousOn_symm.mono (by rintro _ ⟨v,hv,rfl⟩; exact mem v hv.1))
    have adr (w) (hw : w ∈ D) : a w ∈ R := by
      obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩ := hw
      rw [hm,m.right_inv (mem v hv.1)]
      exact hv.2
    have gc := connected_resolution_preimage g D pr.isClosedMap dc (fun w h ↦ good w (adr w h))
    have eq : l '' (k ⁻¹' (j ⁻¹' V)) = g ⁻¹' D := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        have hr : f (e w.val) ∈ R := by rw [fac]; exact w.property.2
        exact ⟨_,⟨e w.val,⟨hw,hr⟩,rfl⟩,by rw [fac,inv _ w.property.1]; rfl⟩
      rintro ⟨_,⟨v,⟨hv,hr⟩,rfl⟩,he⟩
      obtain ⟨w,hw,eq⟩ := hn hv
      have gz : g z = w := by rw [← he,← eq,inv w hw]
      have fe : f (e z) = f v := by rw [fac,gz,eq]
      have hz : z ∈ T := by
        change g z ∈ S ∩ a ⁻¹' R
        rw [gz]
        exact ⟨hw,show a w ∈ R from eq.symm ▸ (show f v ∈ R from hr)⟩
      have ev := inj (show f (e z) ∈ R from fe.symm ▸ (show f v ∈ R from hr)) hr fe
      exact ⟨⟨z,hz⟩,show e z ∈ V from ev.symm ▸ hv,rfl⟩
    rw [← eq] at gc
    exact ⟨gc.1.of_image,ot.isOpenEmbedding_subtypeVal.isInducing.isPreconnected_image.mp gc.2⟩
  have van (t : T) (γ : FundamentalGroup T t) : FundamentalGroup.map (j.comp k) t γ = 1 := by
    change γ.toPath.map (e.comp l) = .refl (e (l t))
    have h : γ.toPath.map l = .refl (l t) := kill l (fun w ↦ w.property.1.1) t γ
    rw [Path.Homotopic.Quotient.map_comp,h]
    rfl
  let K := f ⁻¹' {a u}
  have sub : K ⊆ N := fun y hy ↦ ⟨u,⟨uw,hu⟩,(show f y = a u from hy).symm⟩
  let r : C(K,N) := ⟨inclusion sub,continuous_inclusion sub⟩
  obtain ⟨y,hy⟩ := hne
  let b : K := ⟨y,hy⟩
  refine ⟨b,fun γ ↦ ?_⟩
  change γ.toPath.map (j.comp r) = .refl (j (r b))
  rw [Path.Homotopic.Quotient.map_comp]
  exact kill_dense j k dk small van (r b) (FundamentalGroup.map r b γ)

/-- Split the endpoint covering near the chosen fibre only. A loop on the
common model dies there in the ambient fundamental group, by injectivity of
its projection to the second smooth source. -/
private theorem kill_near [LocallyPathConnectedSpace B] [T2Space B]
    (b : C(Z,B)) (c : C(B,A)) (pc : IsProperMap c)
    (sc : ∀ y : B, ∃ V : Set B, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V)
    (bi : ∀ z, Function.Injective (FundamentalGroup.map b z))
    (u : A) [LocallyPathConnectedSpace ↥(c ⁻¹' {u})]
    (hc : IsConnected (c ⁻¹' {u})) (hz : VanishingLoops (c ⁻¹' {u})) :
    ∃ W : Set A, IsOpen W ∧ u ∈ W ∧
      ∀ {D : Type} [TopologicalSpace D] (l : C(D,Z)), (∀ d, c (b (l d)) ∈ W) →
        ∀ d γ, FundamentalGroup.map l d γ = 1 := by
  obtain ⟨W,ow,uw,T,_,_,sub,split⟩ := FibreStep.split_near sc pc u hc hz
  refine ⟨W,ow,uw,?_⟩
  intro D _ l hl d γ
  let r : C(D,T) := ⟨fun w ↦ ⟨b (l w),sub (hl w)⟩,(b.comp l).continuous.subtype_mk _⟩
  obtain ⟨s,_,he⟩ := split (endpoint_covering sc (b (l d))) (r d) ⟨b (l d),.refl _⟩ rfl
  apply bi (l d)
  rw [map_one]
  change (γ.toPath.map l).map b = .refl (b (l d))
  rw [← Path.Homotopic.Quotient.map_comp]
  exact Endpoint.map_eq_one sc (b.comp l) (s ∘ r) (s.continuous.comp r.continuous)
    (fun w ↦ he (r w)) d γ

end Positive.TheoremSix.Comparison51

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.Analytic Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.TheoremSix.Comparison50
open private graph from TestKlt50Change
open private smooth_charts from SixFibreStep
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 7800
namespace Positive.TheoremSix.Comparison51
variable {X I A L : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {v : I ⟶ Sp ℂ} {P : Resolution.Model v} {p : P.Y ⟶ X}
    {l : L ⟶ A} [IsOpenImmersion l] {w : L ⟶ Sp ℂ} {Q : Resolution.Model w} {q : Q.Y ⟶ A}
    {s : (Sp ℂ).pt ℂ}

/-- The inverse image of the *first* good locus is smooth on the second
base. In particular nothing about the second resolution over it is input. -/
private theorem smooth_good (hp : P.Resolves i π p) (j : A ⟶ X) [Etale j]
    (u : (j ≫ π).An s) (hu : j.an (π' := π) rfl u ∈ locus i π s) :
    u.val.support ∈ (j ≫ π).smoothLocus := by
  have si : Smooth (i ≫ π) := by
    rw [← hp.comm,Category.assoc,hp.over]
    infer_instance
  let m := pullback.snd i j
  have h : Smooth (m ≫ j ≫ π) := by
    rw [← Category.assoc,show m ≫ j = pullback.fst i j ≫ i from pullback.condition.symm,
      Category.assoc]
    infer_instance
  have eq : m ⁻¹ᵁ (j ≫ π).smoothLocus = ⊤ := by
    rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top_iff.mpr h]
  have hm : u.val.support ∈ range m := by
    unfold m
    rw [IsOpenImmersion.range_pullbackSnd]
    exact hu
  obtain ⟨z,hz⟩ := hm
  rw [← hz]
  change z ∈ m ⁻¹ᵁ (j ≫ π).smoothLocus
  rw [eq]
  trivial

/-- The connectedness and loop test at a single geometric point descends
from *any* resolution of *any étale neighbourhood* with a chosen point
above it. No comparison elsewhere, no compatibility of good opens, and no
normality or separatedness of the bases are assumed. -/
theorem fibre_of_etale_fibre (hp : P.Resolves i π p) (hd : DenseRange i)
    (j : A ⟶ X) [Etale j] (u : (j ≫ π).An s) (hq : Q.Resolves l (j ≫ π) q) (hl : DenseRange l)
    (hc : _root_.IsConnected (q.an hq.over ⁻¹' {u})) (hz : VanishingLoops (q.an hq.over ⁻¹' {u})) :
    let x := j.an (π' := π) rfl u
    _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧ VanishingLoops (p.an hp.over ⁻¹' {x}) := by
  let r := q ≫ j
  have dense : DenseRange (pullback.snd i r) := by
    rw [DenseRange,IsOpenImmersion.range_pullbackSnd]
    refine Q.dense.dense_of_mapsTo Q.j.continuous
      ((show Dense (range i) from hd).preimage (l ≫ j).isOpenMap) ?_
    intro z hz
    change r (Q.j z) ∈ range i
    rw [← Scheme.Hom.comp_apply,show Q.j ≫ r = l ≫ j by unfold r; rw [← Category.assoc,hq.comm]]
    exact hz
  obtain ⟨N,t,d,ht,sq⟩ := graph hp r Q.π
  have wd : d ≫ P.π = N.π := by
    rw [← hp.over,← Category.assoc,sq,Category.assoc]
    unfold r
    rw [Category.assoc,hq.over,ht.over]
  let f : C(P.π.An s,π.An s) := ⟨p.an hp.over,p.continuous_an hp.over⟩
  let a : C((j ≫ π).An s,π.An s) := ⟨j.an rfl,j.continuous_an rfl⟩
  let e : C(N.π.An s,P.π.An s) := ⟨d.an wd,d.continuous_an wd⟩
  let b : C(N.π.An s,Q.π.An s) := ⟨t.an ht.over,t.continuous_an ht.over⟩
  let c : C(Q.π.An s,(j ≫ π).An s) := ⟨q.an hq.over,q.continuous_an hq.over⟩
  let g := c.comp b
  have ha : IsLocalHomeomorph a := j.isLocalHomeomorph_an rfl
  have fac (z) : f (e z) = a (g z) := by
    apply Subtype.ext
    change p.pt (d.pt z.val) = j.pt (q.pt (t.pt z.val))
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp q j,← Scheme.pt.pt_comp,sq]
  have := hq.projective
  have := IsQuasiProjective.isSeparated P.π
  have := IsQuasiProjective.isSeparated Q.π
  have := smooth_lpc N.π s
  have := smooth_lpc P.π s
  have := smooth_lpc Q.π s
  have : LocallyPathConnectedSpace ↥(c ⁻¹' {u}) := resolution_fibre_lpc q hq.over u
  obtain ⟨op,_,_,_,inj,den⟩ := analytic_resolution hp s hd
  obtain ⟨_,_,pt,_,_,_⟩ := analytic_resolution ht s dense
  obtain ⟨_,_,pq,_,_,_⟩ := analytic_resolution hq s hl
  have pg : IsProperMap g := pq.comp pt
  have hb (z : Q.π.An s) := smooth_fibre ht dense z (by
    rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr (inferInstance : Smooth Q.π)]; trivial)
  have bi := resolution_injective_of_fibre_loops (s := s) ht dense (fun z _ ↦ hb z)
  have cg (v : (j ≫ π).An s) (cv : _root_.IsConnected (c ⁻¹' {v})) :
      _root_.IsConnected (g ⁻¹' {v}) :=
    connected_resolution_preimage b _ pt.isClosedMap cv (fun z _ ↦ (hb z).1)
  have good (v) (hv : a v ∈ locus i π s) : _root_.IsConnected (g ⁻¹' {v}) :=
    cg v (smooth_fibre hq hl v (smooth_good hp j v hv)).1
  have image := fibre_image f a e g fac ha.isOpenMap pg den inj (fun v hv ↦ (good v hv).1) u
  have con : _root_.IsConnected (f ⁻¹' {a u}) := image ▸ (cg u hc).image e e.continuous.continuousOn
  obtain ⟨W,ow,uw,kill⟩ := kill_near b c pq smooth_charts bi u hc hz
  refine ⟨con,sheet f a e g fac ha pg op den inj ?_ good u ow uw kill con.1⟩
  intro y V hv
  have eq : f ⁻¹' locus i π s = P.π.anSupport s ⁻¹' range P.j := by
    ext z
    change z.val.support ∈ p ⁻¹' range i ↔ z.val.support ∈ range P.j
    rw [hp.preimage]
  rw [eq]
  exact punctured_charts P.j.isOpenEmbedding.isOpen_range P.dense y hv

#print axioms fibre_of_etale_fibre
end Positive.TheoremSix.Comparison51
