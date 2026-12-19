import GenusKltLoops40

/-!
# §6: a high-codimension collision cannot occur on a flat branch

We work with the normalization of the actual finite étale detector. Over the
big open the two graphs of a deck map and the identity are disjoint. Their
characteristic function separates the graphs. At a fixed point flat base
change and Hartogs would force the two evaluations to agree. No regularity
of the normalization or of the base is needed, and the detector need not be
Galois. Flatness here is *not* asserted to follow from klt.
-/
noncomputable section
open Set Topology Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm Q478.Cover
open Positive.PathGeneration Positive.PathGeneration.LocalSystem
open Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000

namespace Positive.TheoremSix.KltDescent
section Functions
variable {T U W X : Scheme.{0}}

private theorem raw_app (f : U ⟶ T) (s : Γ(T, ⊤)) :
    U.toSpecΓ.spCoord (f.appTop s) = f.rawMap (T.toSpecΓ.spCoord s) := by
  rw [← Scheme.Hom.comp_spCoord, Scheme.toSpecΓ_naturality]
  exact (U.toSpecΓ.spCoord_comp_map f.appTop.hom s).symm

private theorem raw_ext {s t : Γ(T, ⊤)} (h : T.toSpecΓ.spCoord s = T.toSpecΓ.spCoord t) :
    s = t := by
  apply T.germOs_ext
  intro x _
  rw [← Scheme.Hom.spCoord_toSpecΓ, ← Scheme.Hom.spCoord_toSpecΓ, h]

private theorem raw_global {s : T.Raw} (h : ∀ x, T.RegAt x s) :
    ∃ a : Γ(T, ⊤), T.toSpecΓ.spCoord a = s := by
  have hr : T.RegOn (⊤ : T.Opens) s := fun x _ ↦ h x
  exact ⟨hr.sectionOf, funext fun x ↦
    (Scheme.Hom.spCoord_toSpecΓ _ x).trans (hr.germOs_sectionOf _ trivial)⟩

/-- The global function ring does not change on deleting a closed subset of
codimension at least two from a normal integral scheme. -/
theorem functions_big_open [AlgebraicGeometry.IsIntegral T] [IsLocallyNoetherian T]
    (hn : nnNormal T) (V : T.Opens) (big : ∀ x : T, Order.coheight x ≤ 1 → x ∈ V) :
    IsIso V.ι.appTop := by
  have hm : genericPoint T ∈ V := big _ (by
    rw [Order.coheight_eq_zero.mpr (show IsMax (genericPoint T) from
      fun _ _ ↦ Scheme.le_iff_specializes.mpr (genericPoint_specializes _))]; exact bot_le)
  have := Opens.isDominant_ι (V.isOpen.dense ⟨_, hm⟩)
  have := IsSchemeTheoreticallyDominant.of_isDominant V.ι
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · exact V.ι.app_injective ⊤
  intro s
  have dvr (x : T) (hx : IsDiscreteValuationRing (T.presheaf.stalk x)) :
      x ∈ range V.ι := by
    rw [V.range_ι]
    have eq := ringKrullDim_stalk_eq_coheight x
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at eq
    exact big _ (by exact_mod_cast eq.ge)
  have reg : (V.ι.lineMap 1).Reg (V.toScheme.toSpecΓ.spCoord s) := by
    rw [map_one]
    exact fun x ↦ (V.toScheme.toSpecΓ.regAt_spCoord _ x).line
  obtain ⟨a, ha, eq⟩ := extends_of_dvr (fun x ↦ (hn x).2) dvr reg
  obtain ⟨b, hb⟩ := raw_global (fun x ↦ T.regAt_𝒪.mp (ha x))
  exact ⟨b, raw_ext ((raw_app _ _).trans (by rw [hb]; exact eq))⟩

/-- Two disjoint sections of a separated étale map can be distinguished by
one global function. This does not require the ambient scheme to be affine. -/
private theorem distinguish (q : W ⟶ U) [Etale q] [IsSeparated q] (a b : U ⟶ W)
    (ha : a ≫ q = 𝟙 U) (dis : ∀ x, b x ∉ range a) :
    ∃ s : Γ(W, ⊤), a.appTop s = 0 ∧ b.appTop s = 1 := by
  classical
  have : Etale (a ≫ q) := by rw [ha]; infer_instance
  have := Etale.of_comp a q
  have : IsClosedImmersion (a ≫ q) := by rw [ha]; infer_instance
  have := IsClosedImmersion.of_comp a q
  have ho := a.isOpenMap.isOpen_range
  have hc := a.isClosedEmbedding.isClosed_range
  let s : W.Raw := fun z ↦ if z ∈ range a then 0 else 1
  have hs (z : W) : W.RegAt z s := by
    by_cases h : z ∈ range a
    · apply (W.regAt_zero z).congr
      filter_upwards [ho.mem_nhds h] with t ht
      exact (ite_eq_left ht).symm
    apply (W.regAt_one z).congr
    filter_upwards [hc.isOpen_compl.mem_nhds h] with t ht
    exact (ite_eq_right ht).symm
  obtain ⟨t, ht⟩ := raw_global hs
  refine ⟨t,raw_ext ?_,raw_ext ?_⟩
  · rw [raw_app,ht,map_zero]
    funext x
    simp only [Scheme.Hom.rawMap_apply,s,ite_eq_left (mem_range_self x),map_zero,Pi.zero_apply]
  rw [raw_app,ht,map_one]
  funext x
  simp only [Scheme.Hom.rawMap_apply,s,ite_eq_right (dis x),map_one,Pi.one_apply]

/-- Flat base change forces equality of the evaluations on all functions on
this fibre product, not merely on the functions from the two factors. -/
private theorem same_value {K : Type} [Field K] [CompactSpace U] [QuasiSeparatedSpace U] [IsAffine W]
    (j : U ⟶ T) [IsIso j.appTop] (t : T.pt K) (a b : T ⟶ W) (eq : a.pt t = b.pt t)
    (i : U ⟶ X) (f : W ⟶ X) [Flat f] (S : X.Opens) (hS : IsAffineOpen S)
    (hW : ⊤ ≤ f ⁻¹ᵁ S) (hU : ⊤ ≤ i ⁻¹ᵁ S)
    (α β : U ⟶ pullback i f)
    (ha : α ≫ pullback.fst i f = 𝟙 U) (hb : β ≫ pullback.fst i f = 𝟙 U)
    (ha' : α ≫ pullback.snd i f = j ≫ a) (hb' : β ≫ pullback.snd i f = j ≫ b) :
    α.appTop ≫ inv j.appTop ≫ t.hom.appTop = β.appTop ≫ inv j.appTop ≫ t.hom.appTop := by
  have hH : ⊤ = (pullback.fst i f) ⁻¹ᵁ ⊤ ⊓ (pullback.snd i f) ⁻¹ᵁ ⊤ := by simp
  have sq := (isIso_pushoutSection_iff ..).mp
    (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right (IsPullback.of_hasPullback i f)
      hW hU hH hS (isAffineOpen_top W) isCompact_univ isQuasiSeparated_univ)
  rw [Scheme.Hom.appLE_top, Scheme.Hom.appLE_top] at sq
  apply sq.hom_ext
  · rw [← Category.assoc, ← Scheme.Hom.comp_appTop, ha,
      ← Category.assoc _ β.appTop, ← Scheme.Hom.comp_appTop, hb]
  have he : t.hom ≫ a = t.hom ≫ b := congrArg Scheme.pt.hom eq
  rw [← Category.assoc, ← Scheme.Hom.comp_appTop, ha',
    ← Category.assoc _ β.appTop, ← Scheme.Hom.comp_appTop, hb',
    Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, he]

/-- Two sections which intersect agree at a point over its residue field.
This keeps track of the maps on residue fields, not only the supports. -/
private theorem meet (q : W ⟶ U) (a b : U ⟶ W)
    (ha : a ≫ q = 𝟙 U) (hb : b ≫ q = 𝟙 U) (x : U) (h : b x ∈ range a) :
    a.pt (U.ptRes x) = b.pt (U.ptRes x) := by
  have hs : Function.Surjective (U.ptRes x).eval := by
    rw [← Set.range_eq_univ, ← Scheme.pt.coe_evalField, Scheme.pt.evalField_ptRes]
    rfl
  apply Scheme.pt.ext_of_surjective_eval q hs
  · rw [← Scheme.pt.pt_comp, ha, Scheme.pt.pt_id]
  · rw [← Scheme.pt.pt_comp, hb, Scheme.pt.pt_id]
  obtain ⟨y,hy⟩ := h
  have e := congrArg (fun z ↦ q z) hy
  change q (a y) = q (b x) at e
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha, hb] at e
  change y = x at e
  rw [Scheme.pt.support_pt, Scheme.pt.support_pt, Scheme.pt.support_ptRes, ← e]
  exact e.symm ▸ hy

private theorem etale_over (f : W ⟶ X) (i : U ⟶ X) (V : X.Opens)
    [Etale (pullback.snd f V.ι)] (sub : range i ⊆ V) : Etale (pullback.fst i f) := by
  let l := IsOpenImmersion.lift V.ι i (by rwa [V.range_ι])
  have eq : l ≫ V.ι = i := IsOpenImmersion.lift_fac ..
  let q := pullback.snd f V.ι
  have sq := (IsPullback.of_hasPullback q l).paste_horiz (IsPullback.of_hasPullback f V.ι)
  rw [eq] at sq
  rw [← sq.flip.isoPullback_inv_fst]
  infer_instance

end Functions

section Stalk
open KltPrime
open private stalk_square from SixKltPrime
variable {N X T U : Scheme.{0}}

/-- Work over an open of a local scheme. The two graphs in the base change
of `r` admit a separating function even though the map from the local scheme
itself is not locally of finite type. -/
private theorem separate_graphs (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    (r : N ⟶ X) [LocallyOfFiniteType r] [IsSeparated r] (D : End N) (base : D ≫ r = r)
    (O : N.Opens) (avoid : ∀ t : N.pt ℂ, D.pt t = t → t.support ∉ O)
    (v : U ⟶ N) (mem : ∀ x, v x ∈ O) [Etale (pullback.fst (v ≫ r) r)] :
    ∃ s : Γ(pullback (v ≫ r) r, ⊤),
      (pullback.lift (𝟙 U) v (by rw [Category.id_comp])).appTop s = 0 ∧
      (pullback.lift (𝟙 U) (v ≫ D) (by rw [Category.id_comp,Category.assoc,base])).appTop s = 1 := by
  let i := v ≫ r
  let a : U ⟶ pullback i r := pullback.lift (𝟙 U) v (by rw [Category.id_comp])
  let b : U ⟶ pullback i r := pullback.lift (𝟙 U) (v ≫ D)
    (by rw [Category.id_comp, Category.assoc,base])
  apply distinguish (pullback.fst i r) a b (pullback.lift_fst ..)
  intro x hx
  have eq := meet (pullback.fst i r) a b (pullback.lift_fst ..) (pullback.lift_fst ..) x hx
  have pt := congrArg (pullback.snd i r).pt eq
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, show a ≫ pullback.snd i r = v from
    pullback.lift_snd .., show b ≫ pullback.snd i r = v ≫ D from pullback.lift_snd ..,
    Scheme.pt.pt_comp] at pt
  obtain ⟨t,_,ht,hm⟩ := complex_fixed_in_open (r ≫ π) D _ pt.symm O
    (by rw [Scheme.pt.support_pt,Scheme.pt.support_ptRes]; exact mem x)
  exact avoid t ht hm

/-- Localizing the second factor does not lose the separating function:
pull it back from the larger fibre product. -/
private theorem flat_obstruction {K : Type} [Field K] (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    (r : N ⟶ X) [LocallyOfFiniteType r] [IsSeparated r] (D : End N) (base : D ≫ r = r)
    (O : N.Opens) (avoid : ∀ t : N.pt ℂ, D.pt t = t → t.support ∉ O)
    (V : X.Opens) [Etale (pullback.snd r V.ι)]
    [IsAffine T] [CompactSpace U] [QuasiSeparatedSpace U]
    (k : T ⟶ N) (b : T ⟶ T) (hk : b ≫ k = k ≫ D) (t : T.pt K) (fix : b.pt t = t)
    (j : U ⟶ T) [IsIso j.appTop] (mem : ∀ x, k (j x) ∈ O) (hV : ∀ x, r (k (j x)) ∈ V)
    (S : X.Opens) (hS : IsAffineOpen S) (hT : ⊤ ≤ (k ≫ r) ⁻¹ᵁ S) : ¬ Flat (k ≫ r) := by
  intro flat
  let f := k ≫ r
  let v := j ≫ k
  let i := v ≫ r
  have et : Etale (pullback.fst i r) := etale_over r i V (by rintro _ ⟨x,rfl⟩; exact hV x)
  obtain ⟨s,sa,sb⟩ := separate_graphs π r D base O avoid v mem
  have eq : b ≫ f = f := by unfold f; rw [← Category.assoc,hk,Category.assoc,base]
  have ji : j ≫ f = i := (Category.assoc j k r).symm
  let α : U ⟶ pullback i f := pullback.lift (𝟙 U) j (by rw [Category.id_comp, ji])
  let β : U ⟶ pullback i f := pullback.lift (𝟙 U) (j ≫ b)
    (by rw [Category.id_comp,Category.assoc,eq,ji])
  let L : pullback i f ⟶ pullback i r := pullback.lift (pullback.fst i f) (pullback.snd i f ≫ k)
    (by rw [Category.assoc]; exact pullback.condition)
  have ea : α ≫ L = pullback.lift (𝟙 U) v (by rw [Category.id_comp]) := by
    apply pullback.hom_ext <;> simp [α,L,v]
  have eb : β ≫ L = pullback.lift (𝟙 U) (v ≫ D)
      (by rw [Category.id_comp,Category.assoc,base]) := by
    apply pullback.hom_ext <;> simp [β,L,v,hk]
  have eval := same_value j t (𝟙 T) b ((Scheme.pt.pt_id _).trans fix.symm) i f S hS hT
    (fun x _ ↦ hT (show j x ∈ (⊤ : T.Opens) from trivial)) α β
    (pullback.lift_fst ..) (pullback.lift_fst ..) (by simp [α]) (pullback.lift_snd ..)
  have he := congrArg (fun g ↦ L.appTop ≫ g) eval
  rw [← Category.assoc, ← Category.assoc _ β.appTop, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, ea, eb] at he
  let φ := inv j.appTop ≫ t.hom.appTop
  have e : φ ((pullback.lift (𝟙 U) v (by rw [Category.id_comp])).appTop s) =
      φ ((pullback.lift (𝟙 U) (v ≫ D) (by rw [Category.id_comp,Category.assoc v D r,base])).appTop s) :=
    ConcreteCategory.congr_hom he s
  rw [sa, sb, map_zero, map_one] at e
  exact zero_ne_one e

private theorem normal_spec (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    nnNormal (Sp R) := by
  intro x
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ _ x.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv (Sp.osEquiv x).symm⟩

/-- A fixed point away from the free big open detects nonflatness **on the
individual stalk**, not just on every saturated neighbourhood of its image. -/
theorem nonflat_of_fixed {K : Type} [Field K] (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    (r : N ⟶ X) [LocallyOfFiniteType r] [IsSeparated r] (hn : nnNormal N)
    (D : End N) (base : D ≫ r = r) (O : N.Opens)
    (avoid : ∀ t : N.pt ℂ, D.pt t = t → t.support ∉ O)
    (V : X.Opens) [Etale (pullback.snd r V.ι)]
    (big : ∀ y, Order.coheight y ≤ 1 → y ∈ O ∧ r y ∈ V)
    (t : N.pt K) (fix : D.pt t = t) : ¬ (r.mapOs t.support).Flat := by
  intro flat
  have := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  let R := N.Os t.support
  have : IsDomain R := (hn _).1
  have : IsIntegrallyClosed R := (hn _).2
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (N.presheaf.stalk t.support))
  let k : Sp R ⟶ N := (N.ptOs t.support).hom
  have : IsPreimmersion k := inferInstanceAs (IsPreimmersion (N.fromSpecStalk t.support))
  let b : Sp R ⟶ Sp R := Sp.map (D.mapOs' t.support t.support (congrArg Scheme.pt.support fix))
  have comm : b ≫ k = k ≫ D := stalk_square D _
  let a : (Sp R).pt K := Sp.pt t.evalOs
  have ak : k.pt a = t := Scheme.pt.ptOs_map_evalOs t
  have ba : b.pt a = a := by
    apply k.pt_injective
    rw [← Scheme.pt.pt_comp,comm,Scheme.pt.pt_comp,ak,fix]
  let U := k ⁻¹ᵁ (O ⊓ r ⁻¹ᵁ V)
  have hU : IsIso U.ι.appTop := functions_big_open (normal_spec R) U fun y hy ↦
    big (k y) ((k.coheight_of_flat_locallyQuasiFinite y).trans_le hy)
  obtain ⟨_,⟨S,hS,rfl⟩,ht,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (r t.support)) isOpen_univ
  have sub : ⊤ ≤ (k ≫ r) ⁻¹ᵁ S := by
    intro y _
    have spec : k y ⤳ t.support := by
      change k y ∈ {x : N | x ⤳ t.support}
      rw [← Scheme.range_fromSpecStalk]
      exact ⟨y,rfl⟩
    exact (spec.map r.continuous).mem_open S.isOpen ht
  have : Flat (Sp.map (r.mapOs t.support)) := Flat.SpecMap_iff.mpr flat
  have flat' : Flat (k ≫ r) := by
    rw [show k ≫ r = Sp.map (r.mapOs t.support) ≫ (X.ptOs (r t.support)).hom from
      congrArg Scheme.pt.hom (Scheme.pt_ptOs r t.support)]
    infer_instance
  have : AlgebraicGeometry.IsNoetherian (Sp R) := .mk
  have := QuasiCompact.compactSpace_of_compactSpace U.ι
  exact flat_obstruction π r D base O avoid V k b comm a ba U.ι
    (fun x ↦ x.property.1) (fun x ↦ x.property.2) S hS sub flat'

private theorem diagonal_field {K : Type} [Field K] {A : Scheme.{0}} (f : A ⟶ X) [IsSeparated f]
    (z : (pullback f f).pt K) : z.support ∈ range (pullback.diagonal f) ↔
      (pullback.fst f f).pt z = (pullback.snd f f).pt z := by
  change z ∈ Scheme.pt.support ⁻¹' range (pullback.diagonal f) ↔ _
  rw [← Scheme.Hom.range_pt_support]
  constructor
  · rintro ⟨t,rfl⟩
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,pullback.diagonal_fst,pullback.diagonal_snd]
  · intro h
    refine ⟨(pullback.fst f f).pt z,Scheme.pt.ext ?_⟩
    apply pullback.hom_ext
    · change (z.hom ≫ pullback.fst f f) ≫ pullback.diagonal f ≫ pullback.fst f f = _
      rw [pullback.diagonal_fst,Category.comp_id]
    · change (z.hom ≫ pullback.fst f f) ≫ pullback.diagonal f ≫ pullback.snd f f = _
      rw [pullback.diagonal_snd,Category.comp_id]
      exact congrArg Scheme.pt.hom h

/-- The fixed locus is closed for the relative separated morphism, and
membership is tested by *field-valued* points even at nonclosed supports. -/
private theorem fixed_closed (r : N ⟶ X) [IsSeparated r] (D : End N) (base : D ≫ r = r) :
    ∃ Z : Set N, IsClosed Z ∧ ∀ {K : Type} [Field K] (t : N.pt K),
      t.support ∈ Z ↔ D.pt t = t := by
  let L := pullback.lift D (𝟙 N) (base.trans (Category.id_comp _).symm)
  refine ⟨L ⁻¹' range (pullback.diagonal r),
    (pullback.diagonal r).isClosedEmbedding.isClosed_range.preimage L.continuous,?_⟩
  intro K _ t
  rw [mem_preimage,← Scheme.pt.support_pt,diagonal_field,← Scheme.pt.pt_comp,
    ← Scheme.pt.pt_comp,pullback.lift_fst,pullback.lift_snd,Scheme.pt.pt_id]

end Stalk

section Detector
open KltGerm KltPrime KltTransport KltFibre KltTopology KltLocalFixed KltFibrePrime
open private lift_normalization from SixKltGerm
open private closed_image_pt from SixKltFibre
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {period : π.An s₀ → Set (Fil V)}

private theorem free_deck (hp : P.Resolves i π p)
    {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (de : d ≫ e = e) (ne : d ≠ 1) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    let u := g.toNormalization
    ∃ D : End g.normalization, u ≫ D = d ≫ u ∧ D ≫ g.fromNormalization = g.fromNormalization ∧
      ∀ t : g.normalization.pt ℂ, D.pt t = t → t.support ∉ isoLocus u := by
  have := hp.projective
  have := IsProjective.isProper p
  intro g u
  let r := g.fromNormalization
  obtain ⟨hf,_,hs,_⟩ := detector_modification hp e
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
      rw [Subsingleton.elim a (IsLocalRing.closedPoint ℂ)]
      exact mem
    apply ne
    apply KltLocalFixed.deck_eq_one_of_fixed e d de z.val
    exact Scheme.pt.ext ((existsUnique_lift_of_range_subset_isoLocus t.hom sub).unique
      (congrArg Scheme.pt.hom eq) (congrArg Scheme.pt.hom hz))
  exact ⟨D,comm,base,avoid⟩

/-- A collision for *any* nonidentity deck map forces nonflatness at the
specified branch of the normalization of the actual resolution detector.
No assumption on the order, the fibre embedding dimension or the singularity
type of the normalization is required. -/
theorem branch_nonflat_of_collision (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (de : d ≫ e = e) (ne : d ≠ 1) {K : Type} [Field K] (z : A.pt K) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    let u := g.toNormalization
    u.pt (d.pt z) = u.pt z → ¬ (g.fromNormalization.mapOs (u.pt z).support).Flat := by
  have := hp.projective
  have := IsProjective.isProper p
  intro g u hit
  let r := g.fromNormalization
  obtain ⟨hf,hn',hs,hp',hb⟩ := detector_modification hp e
  have := IsProjective.isProper u
  have := Smooth.isReduced (g ≫ π)
  obtain ⟨_,het,big,_⟩ := detector_quasiEtale hp hd hn e
  obtain ⟨D,comm,base,avoid⟩ := free_deck hp e d de ne
  have act : D.pt (u.pt z) = u.pt (d.pt z) := by
    rw [← Scheme.pt.pt_comp,comm,Scheme.pt.pt_comp]
  exact nonflat_of_fixed π r hn' D base (isoLocus u) avoid (isoLocus p)
    (fun y hy ↦ ⟨codimOne_mem_isoLocus (r ≫ π) hn' hb y hy, big y hy⟩)
    (u.pt z) (act.trans hit)

/-- Through a collision there is a centre *on the normalization*, including
its nonclosed points, consisting entirely of nonflat stalks. Its image carries
collisions for the same deck map, and its codimension is bounded using only
the given branch. -/
theorem nonflat_collision_centre (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (de : d ≫ e = e) (ne : d ≠ 1) (z : A.pt ℂ)
    (hz : ((e ≫ p) ≫ π).pt z = s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    let u := g.toNormalization
    let r := g.fromNormalization
    u.pt (d.pt z) = u.pt z →
      ∃ q : g.normalization, q ⤳ (u.pt z).support ∧ 1 < Order.coheight (r q) ∧
        Order.coheight (r q) ≤ fibreEDim (r.mapOs (u.pt z).support) ∧
        (∀ y, q ⤳ y → ¬ (r.mapOs y).Flat) ∧
        ∀ x : X.pt ℂ, r q ⤳ x.support →
          ∃ w : A.pt ℂ, g.pt w = x ∧ q ⤳ (u.pt w).support ∧ u.pt (d.pt w) = u.pt w := by
  have := hp.projective
  have := IsProjective.isProper p
  intro g u r hit
  obtain ⟨hf,hn',hs,hp',hb⟩ := detector_modification hp e
  have := IsProjective.isProper u
  have := Smooth.isReduced (g ≫ π)
  have := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  obtain ⟨_,het,big,_⟩ := detector_quasiEtale hp hd hn e
  obtain ⟨D,comm,base,avoid⟩ := free_deck hp e d de ne
  have act (w : A.pt ℂ) : D.pt (u.pt w) = u.pt (d.pt w) := by
    rw [← Scheme.pt.pt_comp,comm,Scheme.pt.pt_comp]
  let t := u.pt z
  have ht : t.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := by
    have h : (r ≫ π).pt t = s₀ := by
      unfold t
      rw [← Scheme.pt.pt_comp,← Category.assoc,g.toNormalization_fromNormalization,hz]
    exact (congrArg Scheme.pt.hom h).trans Sp.map_id
  obtain ⟨K,_,w,hw,spec,cod⟩ := fixed_generalization π r D base t ht ((act z).trans hit)
  obtain ⟨Z,cl,test⟩ := fixed_closed r D base
  let q := w.support
  have hq : q ∈ Z := (test w).mpr hw
  have all (y) (hy : q ⤳ y) : ¬ (r.mapOs y).Flat := by
    have hfix := (test (g.normalization.ptRes y)).mp (by
      rw [Scheme.pt.support_ptRes]; exact hy.mem_closed cl hq)
    have hnf := nonflat_of_fixed π r hn' D base (isoLocus u) avoid (isoLocus p)
      (fun a ha ↦ ⟨codimOne_mem_isoLocus (r ≫ π) hn' hb a ha,big a ha⟩) _ hfix
    rwa [Scheme.pt.support_ptRes] at hnf
  refine ⟨q,spec,?_,?_,all,?_⟩
  · rw [detector_coheight hp hn e]
    apply lt_of_not_ge
    intro low
    have mem := codimOne_mem_isoLocus (r ≫ π) hn' hb q low
    obtain ⟨v,_,hv,hv'⟩ := complex_fixed_in_open (r ≫ π) D w hw (isoLocus u) mem
    exact avoid v hv hv'
  · rw [detector_coheight hp hn e]; exact cod
  intro x hx
  have hx' : x.support ∈ r '' closure {q} :=
    hx.mem_closed (r.isClosedMap _ isClosed_closure) ⟨q,subset_closure (mem_singleton _),rfl⟩
  obtain ⟨v,hv,hm⟩ := (closed_image_pt r isClosed_closure x).mp hx'
  obtain ⟨b,hb'⟩ := lift_normalization g x ⟨v,hv⟩
  change u.pt b.val = v at hb'
  have sp : q ⤳ v.support := specializes_iff_mem_closure.mpr hm
  refine ⟨b.val,b.property,by rw [hb']; exact sp,?_⟩
  rw [← act,hb']
  exact (test v).mp (sp.mem_closed cl hq)

/-- The finite prime test only needs the branches which are simultaneously
nonflat and have fibre embedding dimension at least two. The nonflatness
condition is *derived* from a collision in the reverse direction. -/
theorem nonflat_prime_test (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (s : Finset (π.An s₀)) (A : ↥s → SchFT ℂ) (e : ∀ j, (A j).X ⟶ P.Y)
      (hf : ∀ j, IsFinite (e j)) (z : ∀ j, (e j ≫ p).An j.val.val),
      (∀ j, j.val ∉ locus i π s₀ ∧ Etale (e j) ∧ ConnectedSpace (A j).X ∧
        Finite {d : End (A j).X // d ≫ e j = e j}) ∧
      ((∀ y, HasLocalLift M period y) ↔ ∀ j : ↥s,
        letI := hf j
        let g := e j ≫ p
        let u := g.toNormalization
        ¬ (g.fromNormalization.mapOs (u.pt (z j).val).support).Flat →
        1 < fibreEDim (g.fromNormalization.mapOs (u.pt (z j).val).support) →
        ∀ d : {d : End (A j).X // d ≫ e j = e j}, (orderOf d.val).Prime →
          u.pt (d.val.pt (z j).val) ≠ u.pt (z j).val) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨s,A,e,hf,z,data,test⟩ := reduced_prime_test hp hd hn h
  refine ⟨s,A,e,hf,z,data,fun a j _ ↦ test.mp a j,?_⟩
  intro avoid
  apply test.mpr
  intro j g u large d pn hit
  have := hf j
  have := (data j).2.1
  have := (data j).2.2.1
  have ne : d.val ≠ 1 := fun eq ↦ pn.ne_one (by rw [eq,orderOf_one])
  have nf := branch_nonflat_of_collision hp hd hn (e j) d.val d.property ne (z j).val hit
  exact avoid j nf large d pn hit

open private card_one from SixKltFibrePrime
open private preserve from SixKltTransport

/-- One detector, chosen before the fibre and the prime. On its component
a bad fibre forces every branch to be nonflat. Each specified prime and
each branch give a centre of bounded codimension *upstairs*. The prime and
nonflatness of every branch persist over its entire image on complex points.
The detector is required to reach the chosen component, not to be surjective
onto unrelated components. -/
theorem nonflat_prime_loop_centres (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (o : P.π.An s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (_ : IsFinite e), Etale e ∧ ConnectedSpace A.X ∧
      (∀ v : P.π.An s₀, Nonempty (e.An v.val) ↔ Joined o v) ∧
      let g := e ≫ p
      let r := g.fromNormalization
      (∀ x : π.An s₀, ¬ HasLocalLift M period x → ∀ t : r.An x.val,
        ¬ (r.mapOs t.val.support).Flat ∧ 1 < fibreEDim (r.mapOs t.val.support)) ∧
      ∀ (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) (l : ℕ), l.Prime →
        l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) → ∀ t : r.An x.val,
        ∃ q : g.normalization, q ⤳ t.val.support ∧ r q ⤳ x.val.support ∧
          1 < Order.coheight (r q) ∧ Order.coheight (r q) ≤ fibreEDim (r.mapOs t.val.support) ∧
          (∀ y, q ⤳ y → ¬ (r.mapOs y).Flat) ∧
          ∀ y : π.An s₀, r q ⤳ y.val.support →
            ¬ VanishingLoops (p.an hp.over ⁻¹' {y}) ∧ ¬ HasLocalLift M period y ∧
            (∀ b : ↥(p.an hp.over ⁻¹' {y}), l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b)) ∧
            (∃ s : r.An y.val, q ⤳ s.val.support) ∧
            ∀ s : r.An y.val, ¬ (r.mapOs s.val.support).Flat ∧
              1 < fibreEDim (r.mapOs s.val.support) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨A,e,hf,he,ca,_,reach,test⟩ := prime_actions hp hd hn h o
  let g := e ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  have all (x : π.An s₀) (bad : ¬ HasLocalLift M period x) (t : r.An x.val) :
      ¬ (r.mapOs t.val.support).Flat ∧ 1 < fibreEDim (r.mapOs t.val.support) := by
    obtain ⟨v,hv⟩ := (connected_of_normal hp hd hn x).nonempty
    let a : ↥(p.an hp.over ⁻¹' {x}) := ⟨v,hv⟩
    obtain ⟨l,pl,div⟩ := Nat.exists_prime_and_dvd (mt (card_one hp hd hn h x a).mp bad)
    obtain ⟨d,de,ord,_,same⟩ := (test x a t l pl).mp div
    have ne : d ≠ 1 := fun eq ↦ pl.ne_one (ord.symm.trans (by rw [eq,orderOf_one]))
    obtain ⟨z,hz⟩ := lift_normalization g x.val t
    change u.pt z.val = t.val at hz
    have hit := (same z.val hz).trans hz.symm
    have hz' : (g ≫ π).pt z.val = s₀ := by rw [Scheme.pt.pt_comp,z.property]; exact x.property
    rw [← hz]
    exact ⟨branch_nonflat_of_collision hp hd hn e d de ne z.val hit,
      branch_edim_of_collision hp hn e d de ne z.val hz' hit⟩
  refine ⟨A,e,hf,he,ca,reach,all,?_⟩
  intro x a l pl div t
  obtain ⟨d,de,ord,free,same⟩ := (test x a t l pl).mp div
  have ne : d ≠ 1 := fun eq ↦ pl.ne_one (ord.symm.trans (by rw [eq,orderOf_one]))
  obtain ⟨z,hz⟩ := lift_normalization g x.val t
  change u.pt z.val = t.val at hz
  have hz' : (g ≫ π).pt z.val = s₀ := by rw [Scheme.pt.pt_comp,z.property]; exact x.property
  obtain ⟨q,spec,low,dim,nf,special⟩ := nonflat_collision_centre hp hd hn e d de ne z.val hz'
    ((same z.val hz).trans hz.symm)
  rw [hz] at spec dim
  have rt : r t.val.support = x.val.support := congrArg Scheme.pt.support t.property
  refine ⟨q,spec,rt ▸ spec.map r.continuous,low,dim,nf,?_⟩
  intro y hy
  obtain ⟨w,gw,sp,eq⟩ := special y.val hy
  let s : r.An y.val := ⟨u.pt w,by
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact gw⟩
  have persistent (b : ↥(p.an hp.over ⁻¹' {y})) :
      l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b) :=
    (test y b s l pl).mpr ⟨d,de,ord,free,
      preserve g d (by unfold g; rw [← Category.assoc,de]) w s.val rfl eq⟩
  have bad : ¬ HasLocalLift M period y := by
    intro good
    obtain ⟨b,hb⟩ := (connected_of_normal hp hd hn y).nonempty
    have dv := persistent ⟨b,hb⟩
    rw [(card_one hp hd hn h y _).mpr good] at dv
    exact pl.not_dvd_one dv
  exact ⟨fun hv ↦ bad (lift_vanishing hp hd hn h hv),bad,persistent,⟨s,sp⟩,all y bad⟩

end Detector
end Positive.TheoremSix.KltDescent
end
