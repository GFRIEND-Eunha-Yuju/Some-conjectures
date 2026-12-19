import SixKltFibrePrime
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs

/-!
# §6.1: the relative normalization of a finite étale detector

The given dense open need not contain the codimension-one points. Work instead
on the isomorphism locus of the resolution. The resulting finite map is étale
there, and the map to its source is itself a projective birational modification.
The detector need not cover every component. For each nonidentity deck map
we control the codimension of its own collision centres on the base, without
any restriction on its order. No klt comparison is assumed.
-/

open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

namespace Positive.TheoremSix.KltDescent

variable {X Y I A : Scheme.{0}}

/-- The valuation criterion on each clopen irreducible component. Neither
irreducibility of the base nor a choice of a big open is required. -/
theorem codimOne_mem_isoLocus (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] (hn : nnNormal X)
    {f : Y ⟶ X} [IsProper f] [AlgebraicGeometry.IsReduced Y] (hb : Birat f)
    (x : X) (hx : Order.coheight x ≤ 1) : x ∈ isoLocus f := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hc := Scheme.isClopen_component (X := X) (fun z ↦ (hn z).1)
    (irreducibleComponent_mem_irreducibleComponents x)
  let C : X.Opens := ⟨irreducibleComponent x, hc.2⟩
  have : IrreducibleSpace C.toScheme :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  have hnC := Active.nnNormal_of_open C.ι hn
  have : AlgebraicGeometry.IsIntegral C.toScheme := Scheme.isIntegral_of_domain (fun z ↦ (hnC z).1)
  let V := f ⁻¹ᵁ C
  have := isReduced_of_isOpenImmersion V.ι
  have hbC : Birat (f ∣_ C) := by
    obtain ⟨_,j,hj,hd,ho,hd'⟩ := hb
    have sq := isPullback_morphismRestrict j V
    have sq' := sq.paste_horiz (isPullback_morphismRestrict f C)
    exact ⟨_, j ∣_ V, inferInstance, isDominant_fst_of_isPullback_open sq V.ι.isOpenMap,
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq'.flip inferInstance,
      isDominant_fst_of_isPullback_open sq' C.ι.isOpenMap⟩
  let w : C.toScheme := ⟨x,mem_irreducibleComponent⟩
  have hw : Order.coheight w ≤ 1 := by rw [← coheight_eq_of_isOpenImmersion C.ι]; exact hx
  obtain ⟨hdo,hic⟩ := hnC w
  have := ((C.ι ≫ π).smoothAt_codimOne w hw).isRegularLocalRing
  rw [Scheme.coheight_of_regular] at hw
  have he : embeddingDim (C.toScheme.Os w) ≤ 1 := by exact_mod_cast hw
  have : ValuationRing (C.toScheme.presheaf.stalk w) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (C.toScheme.Os w)).out 6 2).mp he
  let W := isoLocus (f ∣_ C)
  have hW : w ∈ W := hbC.mem_isoLocus_of_valuationRing w
  have sq := (isPullback_morphismRestrict (f ∣_ C) W).flip.paste_horiz
    (isPullback_morphismRestrict f C).flip
  exact (isIso_iff_range_subset_isoLocus sq).mp inferInstance ⟨⟨w,hW⟩,rfl⟩

variable {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- In the Stein factorization of the detector, the modification is projective
birational with smooth source, even for a detector of just one component. -/
theorem detector_modification (hp : P.Resolves i π p) (e : A ⟶ P.Y) [IsFinite e] [Etale e] :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    IsFinite g.fromNormalization ∧ nnNormal g.normalization ∧ Smooth (g ≫ π) ∧
      IsProjective g.toNormalization ∧ Birat g.toNormalization := by
  have := hp.projective
  have := IsProjective.isProper p
  intro g
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite g.fromNormalization := Whole.nf_fromNormalization g π
  refine ⟨inferInstance,KltGerm.normal_of_proper_smooth π g,inferInstance,?_,?_⟩
  · obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple P.π
    have hq := (hL.pull_affine e).isQuasiProjective (e ≫ P.π)
    have : IsProjective e := (isProjective_iff e).mpr
      ⟨(IsQuasiProjective.comp_iff e P.π).mp hq,inferInstance⟩
    have : IsProjective (g.toNormalization ≫ g.fromNormalization) := by
      rw [g.toNormalization_fromNormalization]; exact IsProjective.comp e p
    exact IsProjective.of_comp _ g.fromNormalization
  · have sq := (IsPullback.of_hasPullback e P.j).paste_vert hp.isPullback
    have : IsFinite (pullback.snd g i) := by
      unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
    have : IsDominant (pullback.fst g i) := by
      rw [isDominant_iff,DenseRange,IsOpenImmersion.range_pullbackFst]
      change Dense (e ⁻¹' (p ⁻¹' range i))
      rw [hp.preimage]
      exact (show Dense (range P.j) from P.dense).preimage e.isOpenMap
    refine ⟨_,pullback.fst g i,inferInstance,inferInstance,?_,?_⟩
    · rw [← g.toNormalization_normalizationPullback_fst]; infer_instance
    · exact ⟨g.toNormalization.surjective.denseRange.comp
        (pullback.fst g i).denseRange g.toNormalization.continuous⟩

private theorem eq_max {a b : X} (ma : IsMax a) (h : b ⤳ a) : b = a :=
  (h.antisymm (Scheme.le_iff_specializes.mp (ma (Scheme.le_iff_specializes.mpr h)))).eq

private theorem max_unique [IsLocallyNoetherian X] (hn : nnNormal X) {t a b : X}
    (ha : t ≤ a) (hb : t ≤ b) (ma : IsMax a) (mb : IsMax b) : a = b := by
  have hc := Scheme.isClopen_component (X := X) (fun z ↦ (hn z).1)
    (irreducibleComponent_mem_irreducibleComponents t)
  obtain ⟨q,hq⟩ := QuasiSober.sober isIrreducible_irreducibleComponent hc.1
  have h (x : X) (hx : t ≤ x) (m : IsMax x) : q = x :=
    eq_max m (hq.specializes ((Scheme.le_iff_specializes.mp hx).mem_open hc.2 mem_irreducibleComponent))
  exact (h a ha ma).symm.trans (h b hb mb)

/-- The finite map preserves codimensions on *all* components it meets.
The generic point of the component through a lift lands in the good open;
the dimension formula then gives the reverse inequality without assuming flatness. -/
theorem detector_coheight (hp : P.Resolves i π p) (hn : nnNormal X)
    (e : A ⟶ P.Y) [IsFinite e] [Etale e] :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let r := (e ≫ p).fromNormalization
    ∀ t, Order.coheight (r t) = Order.coheight t := by
  have := hp.projective
  have := IsProjective.isProper p
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let g := e ≫ p
  let u := g.toNormalization
  intro r t
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite r := Whole.nf_fromNormalization g π
  have := LocallyOfFiniteType.isLocallyNoetherian (g ≫ π)
  obtain ⟨z,rfl⟩ := u.surjective t
  obtain ⟨a,hza,ma,-⟩ := (g ≫ π).exists_height_eq_height_add_coheight z
  have good : e a ∈ range P.j := by
    have hc := Scheme.isClopen_component (g ≫ π).isDomain_os
      (irreducibleComponent_mem_irreducibleComponents a)
    obtain ⟨b,hb⟩ := QuasiSober.sober isIrreducible_irreducibleComponent hc.1
    have eq : b = a := eq_max ma (hb.specializes mem_irreducibleComponent)
    have ds := (show Dense (range P.j) from P.dense).preimage e.isOpenMap
    rw [← eq]
    exact (hb.mem_open_set_iff (P.j.isOpenEmbedding.isOpen_range.preimage e.continuous)).mpr
      (ds.inter_open_nonempty _ hc.2 ⟨a,mem_irreducibleComponent⟩)
  have ma' : IsMax (r (u a)) := by
    obtain ⟨b,hb⟩ := good
    have eq : r (u a) = i b := by
      change (g.toNormalization ≫ g.fromNormalization) a = i b
      rw [g.toNormalization_fromNormalization]
      change p (e a) = i b
      rw [← hb,← Scheme.Hom.comp_apply,hp.comm]
    rw [eq,← Order.coheight_eq_zero,coheight_eq_of_isOpenImmersion,
      ← coheight_eq_of_isOpenImmersion P.j,hb,e.coheight_of_flat_locallyQuasiFinite]
    exact Order.coheight_eq_zero.mpr ma
  have hu : u z ≤ u a := Scheme.le_iff_specializes.mpr
    ((Scheme.le_iff_specializes.mp hza).map u.continuous)
  have hr : r (u z) ≤ r (u a) := Scheme.le_iff_specializes.mpr
    ((Scheme.le_iff_specializes.mp hu).map r.continuous)
  obtain ⟨x,hx,mx,he⟩ := π.exists_height_eq_height_add_coheight (r (u z))
  have eq := max_unique hn hx hr mx ma'
  refine le_antisymm ?_ (r.coheight_le_of_locallyQuasiFinite _)
  apply (ENat.add_le_add_iff_left (π.height_lt_top (r (u z))).ne).mp
  rw [← he,eq]
  exact (π.height_apply_le r _).trans (((r ≫ π).height_le_height_add_coheight hu).trans
    (add_le_add (Order.height_le_height_apply_of_strictMono r r.strictMono_of_locallyQuasiFinite _) le_rfl))

/-- This single open works for every detector and includes all base points
of codimension at most one. Its inverse image also contains every point of
codimension at most one in the normalization. -/
theorem detector_quasiEtale (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (e : A ⟶ P.Y) [IsFinite e] [Etale e] :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let r := (e ≫ p).fromNormalization
    (∀ x : X, Order.coheight x ≤ 1 → x ∈ isoLocus p) ∧
      Etale (pullback.snd r (isoLocus p).ι) ∧
      (∀ t, Order.coheight t ≤ 1 → r t ∈ isoLocus p) ∧
      ∀ t, Order.coheight t ≤ 1 → r.EtaleAt t := by
  have := hp.projective
  have := IsProjective.isProper p
  have := Smooth.isReduced P.π
  intro r
  have hb : Birat p := by
    refine ⟨_,P.j,inferInstance,⟨P.dense⟩,?_,?_⟩
    · rw [hp.comm]; infer_instance
    · rw [hp.comm]; exact ⟨hd⟩
  have big := codimOne_mem_isoLocus π hn hb
  let U := isoLocus p
  let g := e ≫ p
  have sq := (IsPullback.of_hasPullback e (p ⁻¹ᵁ U).ι).paste_vert
    (isPullback_morphismRestrict p U).flip
  have : IsFinite (pullback.snd g U.ι) := by
    unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  have : Etale (pullback.snd g U.ι) := by
    unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  have : Etale (pullback.snd r U.ι) := by
    change Etale (pullback.snd g.fromNormalization U.ι)
    rwa [← MorphismProperty.cancel_left_of_respectsIso (P := @Etale) (g.normalizationPullback U.ι),
      g.normalizationPullback_snd, ← MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
        (pullback.snd g U.ι).toNormalization, Scheme.Hom.toNormalization_fromNormalization]
  have big' (t) (ht : Order.coheight t ≤ 1) : r t ∈ U :=
    big _ ((detector_coheight hp hn e t).trans_le ht)
  refine ⟨big,this,big',?_⟩
  intro t ht
  have hm : t ∈ range (pullback.fst r U.ι) := by
    rw [IsOpenImmersion.range_pullbackFst,U.opensRange_ι]; exact big' _ ht
  obtain ⟨z,rfl⟩ := hm
  apply Scheme.Hom.EtaleAt.of_open
  rw [pullback.condition]
  exact Scheme.Hom.etaleAt _ _

/-- Field-valued points on the detector cannot collide over any branch of
codimension at most one. Here even the *original* base need not be normal. -/
theorem detector_inj_codimOne (hp : P.Resolves i π p) (e : A ⟶ P.Y) [IsFinite e] [Etale e]
    {K : Type} [Field K] {z z' : A.pt K} :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    Order.coheight (u.pt z).support ≤ 1 → u.pt z' = u.pt z → z' = z := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨hf,hn,hs,hp',hb⟩ := detector_modification hp e
  have := IsProjective.isProper (e ≫ p).toNormalization
  have := Smooth.isReduced ((e ≫ p) ≫ π)
  intro u h eq
  have mem := codimOne_mem_isoLocus ((e ≫ p).fromNormalization ≫ π) hn hb _ h
  have sub : range (u.pt z).hom ⊆ isoLocus u := by
    rintro _ ⟨a,rfl⟩
    rw [Subsingleton.elim a (closedPoint K)]
    exact mem
  apply Scheme.pt.ext
  exact (existsUnique_lift_of_range_subset_isoLocus _ sub).unique (congrArg Scheme.pt.hom eq) rfl

/-- The pointwise collision from `finite_prime_test` is impossible over a
codimension-zero or codimension-one base point, for any nonidentity deck map. -/
theorem deck_eq_one_of_collision_codimOne (hp : P.Resolves i π p)
    (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A] (d : End A) (de : d ≫ e = e)
    (z : A.pt ℂ) (hz : Order.coheight ((e ≫ p).pt z).support ≤ 1) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    u.pt (d.pt z) = u.pt z → d = 1 := by
  have := hp.projective
  have := IsProjective.isProper p
  intro u he
  apply KltLocalFixed.deck_eq_one_of_fixed e d de z
  refine detector_inj_codimOne hp e ?_ he
  have : IsFinite (e ≫ p).fromNormalization := (detector_modification hp e).1
  apply ((e ≫ p).fromNormalization.coheight_le_of_locallyQuasiFinite _).trans
  rw [← Scheme.pt.support_pt,← Scheme.pt.pt_comp,
    Scheme.Hom.toNormalization_fromNormalization]
  exact hz

open KltGerm KltPrime
open private coincidence from SixKltFibrePrime
open private closed_image_pt from SixKltFibre
open private lift_normalization from SixKltGerm

/-- The fixed locus on the normalization of a detector misses the entire
isomorphism locus of the modification. The test works at nonclosed points too. -/
private theorem fixed_away (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] {N : Scheme.{0}}
    (u : A ⟶ N) (r : N ⟶ X) [IsSeparated r]
    [LocallyOfFiniteType r] (D : End N) (base : D ≫ r = r)
    (avoid : ∀ t : N.pt ℂ, D.pt t = t → t.support ∉ isoLocus u) :
    ∃ T : Set N, IsClosed T ∧ (∀ t : N.pt ℂ, t.support ∈ T ↔ D.pt t = t) ∧
      ∀ a ∈ T, a ∉ isoLocus u := by
  obtain ⟨T,cl,test⟩ := coincidence (𝟙 N) r D (by rw [Category.id_comp,base])
  simp only [Scheme.pt.pt_id] at test
  refine ⟨T,cl,test,?_⟩
  intro a ha hu
  have := LocallyOfFiniteType.jacobsonSpace (r ≫ π)
  obtain ⟨b,⟨hb,hm⟩,hc⟩ := nonempty_inter_closedPoints
    (show (T ∩ (isoLocus u : Set N)).Nonempty from ⟨a,ha,hu⟩)
    (cl.isLocallyClosed.inter (isoLocus u).isOpen.isLocallyClosed)
  let t : N.pt ℂ := ⟨pointOfClosedPoint (r ≫ π) b hc⟩
  have eq : t.support = b := pointOfClosedPoint_apply ..
  exact avoid t ((test t).mp (eq.symm ▸ hb)) (eq.symm ▸ hm)

/-- Downstairs collision centres for a **specified** nonidentity deck map.
All their points have codimension at least two. Through every collision there
is a centre of codimension at most the embedding dimension of the unreduced
branch fibre. Every complex specialization on this centre again has a collision
for the very same map, not just for the same prime. No period data are needed. -/
theorem collision_centres (hp : P.Resolves i π p) (hn : nnNormal X)
    (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (de : d ≫ e = e) (ne : d ≠ 1) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    let u := g.toNormalization
    let r := g.fromNormalization
    ∃ Z : Set X, IsClosed Z ∧ (∀ x ∈ Z, 1 < Order.coheight x) ∧
      (∀ x : X.pt ℂ, x.support ∈ Z ↔
        ∃ z : A.pt ℂ, g.pt z = x ∧ u.pt (d.pt z) = u.pt z) ∧
      ∀ z : A.pt ℂ, (g ≫ π).pt z = Sp.pt (RingHom.id ℂ) → u.pt (d.pt z) = u.pt z →
        ∃ q : X, q ⤳ (g.pt z).support ∧ closure {q} ⊆ Z ∧
          Order.coheight q ≤ fibreEDim (r.mapOs (u.pt z).support) := by
  have := hp.projective
  have := IsProjective.isProper p
  intro g u r
  obtain ⟨hf,hn',hs,hp',hb⟩ := detector_modification hp e
  have := IsProjective.isProper u
  have := Smooth.isReduced (g ≫ π)
  have := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  obtain ⟨D,comm,base,-⟩ := descend_power g d (by unfold g; rw [← Category.assoc,de])
    (orderOf d) (pow_orderOf_eq_one d)
  have act (z : A.pt ℂ) : D.pt (u.pt z) = u.pt (d.pt z) := by
    rw [← Scheme.pt.pt_comp,comm,Scheme.pt.pt_comp]
  have avoid (t : g.normalization.pt ℂ) (fix : D.pt t = t) (mem : t.support ∈ isoLocus u) :
      False := by
    obtain ⟨z,hz⟩ := lift_normalization g (r.pt t) ⟨t,rfl⟩
    change u.pt z.val = t at hz
    have eq : u.pt (d.pt z.val) = t := by rw [← act,hz,fix]
    have sub : range t.hom ⊆ isoLocus u := by
      rintro _ ⟨a,rfl⟩
      rw [Subsingleton.elim a (closedPoint ℂ)]
      exact mem
    apply ne
    apply KltLocalFixed.deck_eq_one_of_fixed e d de z.val
    exact Scheme.pt.ext ((existsUnique_lift_of_range_subset_isoLocus t.hom sub).unique
      (congrArg Scheme.pt.hom eq) (congrArg Scheme.pt.hom hz))
  obtain ⟨T,cl,test,away⟩ := fixed_away (π := π) u r D base avoid
  have closed : IsClosed (r '' T) := r.isClosedMap _ cl
  refine ⟨r '' T,closed,?_,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    rw [detector_coheight hp hn e]
    exact lt_of_not_ge fun low ↦ away a ha (codimOne_mem_isoLocus (r ≫ π) hn' hb a low)
  · intro x
    rw [closed_image_pt r cl]
    constructor
    · rintro ⟨t,ht,hm⟩
      obtain ⟨z,hz⟩ := lift_normalization g x ⟨t,ht⟩
      change u.pt z.val = t at hz
      exact ⟨z.val,z.property,by rw [← act,hz]; exact (test t).mp hm⟩
    rintro ⟨z,rfl,eq⟩
    refine ⟨u.pt z,?_,(test _).mpr ((act z).trans eq)⟩
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]
  intro z hz eq
  let t := u.pt z
  have ht : t.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := by
    have h : (r ≫ π).pt t = Sp.pt (RingHom.id ℂ) := by
      unfold t
      rw [← Scheme.pt.pt_comp,← Category.assoc,g.toNormalization_fromNormalization,hz]
    exact (congrArg Scheme.pt.hom h).trans Sp.map_id
  obtain ⟨K,_,w,hw,spec,cod⟩ := fixed_generalization π r D base t ht ((act z).trans eq)
  have hit : w.support ∈ T := by
    by_contra bad
    obtain ⟨v,_,hv,mem⟩ := complex_fixed_in_open (r ≫ π) D w hw ⟨Tᶜ,cl.isOpen_compl⟩ bad
    exact mem ((test v).mpr hv)
  refine ⟨r w.support,?_,closure_minimal (singleton_subset_iff.mpr ⟨_,hit,rfl⟩) closed,?_⟩
  · have rt : r t.support = (g.pt z).support := by
      unfold t
      rw [← Scheme.pt.support_pt,← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]
    exact rt ▸ spec.map r.continuous
  · rw [detector_coheight hp hn e]; exact cod

#print axioms codimOne_mem_isoLocus
#print axioms detector_modification
#print axioms detector_coheight
#print axioms detector_quasiEtale
#print axioms detector_inj_codimOne
#print axioms deck_eq_one_of_collision_codimOne
#print axioms collision_centres
end Positive.TheoremSix.KltDescent
