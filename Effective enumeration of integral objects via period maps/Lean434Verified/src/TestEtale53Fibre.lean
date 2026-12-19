import TestEtale53Descent

/-! # The fibre of an arbitrary resolution over a finite smooth quotient

An orbit presentation on complex points suffices. It may ramify, even above
the chosen point. Neither a group action on a resolution nor a free locus
nor any assumption on monodromy occurs in the statement.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
namespace Positive.TheoremSix.Etale53
open Comparison50 Comparison51
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open TopologicalSpace
open private fibre_image from TestKlt51
open private graph from TestKlt50Change
open private smooth_charts from SixFibreStep

private theorem endpoint_near {Y Z A : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace A] [LocallyPathConnectedSpace Z] [T2Space Z]
    (sc : ∀ z : Z, ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧ SimplyConnectedSpace V)
    (g : C(Z,A)) (e : C(Z,Y)) (pg : IsProperMap g) (t : A)
    [LocallyPathConnectedSpace ↥(g ⁻¹' {t})] (cg : ∀ a, IsConnected (g ⁻¹' {a}))
    (kill : VanishingLoops (g ⁻¹' {t})) :
    ∃ (W : Set A) (b : Y) (s : Z → Endpoint.Class b), IsOpen W ∧ t ∈ W ∧
      ContinuousOn s (g ⁻¹' W) ∧ ∀ z, g z ∈ W → (s z).dest = e z := by
  obtain ⟨W,ow,tw,_,_,pc,⟨z₀,hz⟩,_⟩ := KltTopology.saturated_neighbourhood sc pg cg kill
    (univ_mem (f := 𝓝 t))
  let T := g ⁻¹' W
  have := (ow.preimage g.continuous).locallyPathConnectedSpace
  have := isPathConnected_iff_pathConnectedSpace.mp pc
  let k : C(T,Z) := ⟨Subtype.val,continuous_subtype_val⟩
  have h (γ : FundamentalGroup T z₀) : FundamentalGroup.map (e.comp k) z₀ γ = 1 := by
    change γ.toPath.map (e.comp k) = .refl (e (k z₀))
    have h' : γ.toPath.map k = .refl (k z₀) := hz γ
    rw [Path.Homotopic.Quotient.map_comp,h']; rfl
  obtain ⟨L,cL,eL⟩ := lift_endpoints (e.comp k) z₀ h
  let s := Function.extend (Subtype.val : T → Z) L (fun _ ↦ L z₀)
  have hs (z : T) : s z.val = L z := Subtype.val_injective.extend_apply _ _ z
  refine ⟨W,_,s,ow,tw,continuousOn_iff_continuous_domRestrict.mpr
    (cL.congr fun z ↦ (hs z).symm),fun z hz ↦ ?_⟩
  exact (congrArg Endpoint.Class.dest (hs ⟨z,hz⟩)).trans (eL ⟨z,hz⟩)

variable {X A I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {v : I ⟶ Sp ℂ} {P : Resolution.Model v} {p : P.Y ⟶ X}
    (r : A ⟶ X) [IsFinite r] [Surjective r] [Smooth (r ≫ π)] [IsQuasiProjective (r ≫ π)]
    {G : Type} (D : G → End A)

omit [LocallyOfFiniteType π] [Smooth (r ≫ π)] [IsQuasiProjective (r ≫ π)] in
private theorem orbit_open (base : ∀ j, D j ≫ r = r)
    (orb : ∀ a b : (r ≫ π).An s₀, r.pt a.val = r.pt b.val → ∃ j, (D j).pt a.val = b.val) :
    IsOpenMap (r.an (s := s₀) (π' := π) rfl) := by
  let a : C((r ≫ π).An s₀,π.An s₀) := ⟨r.an rfl,r.continuous_an rfl⟩
  have sur : Function.Surjective a := fun x ↦ (r.mem_range_an rfl x).mpr (r.surjective _)
  have pr : IsProperMap a := r.isProperMap_an rfl
  have qu := pr.isClosedMap.isQuotientMap pr.continuous sur
  have wd (j) : D j ≫ r ≫ π = r ≫ π := by rw [← Category.assoc,base]
  let F (j) : C((r ≫ π).An s₀,(r ≫ π).An s₀) := ⟨(D j).an (wd j),(D j).continuous_an (wd j)⟩
  intro V ov
  apply qu.isOpen_preimage.mp
  have eq : a ⁻¹' (a '' V) = ⋃ j, F j ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨j,hj⟩ := orb x y (congrArg Subtype.val he.symm)
      exact mem_iUnion.mpr ⟨j,show F j x ∈ V by rw [show F j x = y from Subtype.ext hj]; exact hy⟩
    intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    refine ⟨F j x,hj,Subtype.ext ?_⟩
    change r.pt ((D j).pt x.val) = r.pt x.val
    rw [← Scheme.pt.pt_comp,base]
  change IsOpen (a ⁻¹' (a '' V))
  rw [eq]
  exact isOpen_iUnion fun j ↦ ov.preimage (F j).continuous

omit [IsFinite r] [Surjective r] [Smooth (r ≫ π)] [LocallyOfFiniteType π] in
private theorem hit (t : (r ≫ π).An s₀) (d : DenseRange (pullback.snd i r)) :
    ∃ y : A, y ⤳ t.val.support ∧ r y ∈ range i := by
  have : QuasiCompact (r ≫ π) := IsQuasiProjective.quasiCompact
  have := IsQuasiProjective.locallyOfFiniteType (r ≫ π)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (r ≫ π)
  have hc := irreducibleComponent_mem_irreducibleComponents t.val.support
  obtain ⟨U,ho,hu,hU⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hc
  rw [DenseRange,IsOpenImmersion.range_pullbackSnd] at d
  obtain ⟨z,hz,h⟩ := d.inter_open_nonempty _ ho hu
  have hg := hc.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hc)
  exact ⟨_,hg.specializes mem_irreducibleComponent,(hg.specializes (hU hz)).mem_open
    (i.isOpenEmbedding.isOpen_range.preimage r.continuous) h⟩

/-- Arbitrary resolution over a finite smooth orbit presentation. The
source need not be connected. This is a quotient case, not general klt. -/
theorem quotient_fibre (hp : P.Resolves i π p) (hd : DenseRange i) (t : (r ≫ π).An s₀)
    [Finite G] (base : ∀ j, D j ≫ r = r) (per : ∀ j, ∃ N : ℕ, 0 < N ∧ D j ^ N = 1)
    (orb : ∀ a b : (r ≫ π).An s₀, r.pt a.val = r.pt b.val → ∃ j, (D j).pt a.val = b.val) :
    let x := r.an (π' := π) rfl t
    _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧ VanishingLoops (p.an hp.over ⁻¹' {x}) := by
  let f : C(P.π.An s₀,π.An s₀) := ⟨p.an hp.over,p.continuous_an hp.over⟩
  let a : C((r ≫ π).An s₀,π.An s₀) := ⟨r.an rfl,r.continuous_an rfl⟩
  have op : IsOpenMap a := orbit_open r D base orb
  obtain ⟨oR,dR,_,_,fi,df⟩ := analytic_resolution hp s₀ hd
  have dg : DenseRange (pullback.snd i r) := by
    rw [DenseRange,IsOpenImmersion.range_pullbackSnd]
    refine (((r ≫ π).denseRange_anSupport s₀).dense_image ((r ≫ π).anSupport s₀).continuous
      (dR.preimage op)).mono ?_
    rintro _ ⟨z,hz,rfl⟩
    exact hz
  obtain ⟨Z,g,e,hg,sq⟩ := graph hp r (r ≫ π)
  have we : e ≫ P.π = Z.π := by rw [← hp.over,← Category.assoc e p π,sq,Category.assoc g r π,hg.over]
  let b : C(Z.π.An s₀,(r ≫ π).An s₀) := ⟨g.an hg.over,g.continuous_an hg.over⟩
  let m : C(Z.π.An s₀,P.π.An s₀) := ⟨e.an we,e.continuous_an we⟩
  have fac (z) : f (m z) = a (b z) := by
    apply Subtype.ext
    change p.pt (e.pt z.val) = r.pt (g.pt z.val)
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,sq]
  have := hg.projective
  have := IsQuasiProjective.isSeparated P.π
  have := IsQuasiProjective.isSeparated Z.π
  have := smooth_lpc P.π s₀
  have := smooth_lpc Z.π s₀
  have : LocallyPathConnectedSpace ↥(b ⁻¹' {t}) := resolution_fibre_lpc g hg.over t
  obtain ⟨_,_,pg,sg,gi,_⟩ := analytic_resolution hg s₀ dg
  have cf (v : (r ≫ π).An s₀) := smooth_fibre hg dg v (by
    rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr (inferInstance : Smooth (r ≫ π))]; trivial)
  have img := fibre_image f a m b fac op pg df fi (fun v _ ↦ sg v) t
  refine ⟨img ▸ (cf t).1.image m m.continuous.continuousOn,?_⟩
  obtain ⟨W,y,s,ow,tw,cs,es⟩ := endpoint_near smooth_charts b m pg t (fun v ↦ (cf v).1) (cf t).2
  choose u gu using sg
  obtain ⟨V,ov,tv,inv⟩ := orbit_invariance hp hd hg dg sq we t (hit r t dg) D base per orb
    (endpoint_covering smooth_charts y) s ow tw cs es u gu
  have ge : a ⁻¹' locus i π s₀ = locus (pullback.snd i r) (r ≫ π) s₀ := by
    ext z
    change r z.val.support ∈ range i ↔ z.val.support ∈ range (pullback.snd i r)
    rw [IsOpenImmersion.range_pullbackSnd]; rfl
  refine kill_window smooth_charts f a m b fac op pg.isClosedMap oR df fi (by rw [ge]; exact gi)
    ?_ t u gu s (ov.inter ow) ⟨tv,tw⟩ (cs.mono (preimage_mono inter_subset_right))
    (fun z hz ↦ es z hz.2) (fun v hv w hw hr he ↦ inv v hv.1 w hw.1 hr (congrArg Subtype.val he))
  intro z N hn
  have eq : f ⁻¹' locus i π s₀ = P.π.anSupport s₀ ⁻¹' range P.j := by
    ext w
    change w.val.support ∈ p ⁻¹' range i ↔ w.val.support ∈ range P.j
    rw [hp.preimage]
  rw [eq]
  exact punctured_charts P.j.isOpenEmbedding.isOpen_range P.dense z hn

#print axioms quotient_fibre
end Positive.TheoremSix.Etale53
