import TestComponent51
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry Q478.External
open Set
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Whole.Component51
variable {X Y Z : Scheme.{0}}
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] {F : IntermediateField ℚ ℂ}
  {a : Z ⟶ D.U} {z : Z ⟶ Sp F} {b : Y ⟶ D.U} {y : Y ⟶ Sp F}
  {A : AtlasAction D a z} {B : AtlasAction D b y}

/-- Extend a full Definition 3.1 certificate on a saturated clopen piece.
The finite étale cover on the complement is filled in by the identity, but
no point of the complement is added to the open mapping to general type. -/
theorem extend_cert {j : Y ⟶ Z} [IsOpenImmersion j] [IsClosedImmersion j]
    (hj : B.Equivariant A j) (ej : j ≫ z = y) (cert : AtlasCertificate B) :
    AtlasCertificate A := by
  obtain ⟨N,p,m,hm,c,hc,C,hp,O,ho,hd,hi,V,q,hf,het,hs,E,hq,L,hL,hn,hr,
    T,t,hsm,hint,hgi,e,hdim,hsec,g,hg,hgπ,hInv⟩ := cert
  have : IsProjective p := ⟨Fin m,inferInstance,c,hc⟩
  obtain ⟨H,hH,hcl,hHsat⟩ := hj.range_data
  obtain ⟨W,hW,hWsat,_,_,G,hG⟩ := A.complement_data hHsat hcl
  rw [hH] at hW
  have hpj : C.Equivariant A (p ≫ j) := by
    intro P r u v h; simpa only [Category.assoc] using hj (hp h)
  have epj : (p ≫ j) ≫ z = p ≫ y := by rw [Category.assoc,ej]
  obtain ⟨R,hR,hI,_⟩ := AtlasAction.coprod_over hpj hG epj rfl
  let p' := coprod.desc (p ≫ j) W.ι
  let i : N ⟶ N ⨿ W.toScheme := coprod.inl
  have ei : i ≫ p' = p ≫ j := coprod.inl_desc ..
  obtain ⟨proj,dense,iso⟩ := extend_geom p j O hd hi W hW
  have : Nonempty (N ⨿ W.toScheme : Scheme.{0}) := ⟨i (q hn.choose)⟩
  obtain ⟨m',hm',c',hc'⟩ := ProjectiveModel.coordinates p'
  have sat : A.Saturated (j ''ᵁ O ⊔ W) := by
    have u := hj.saturated_image ho
    apply SetLike.ext
    intro x
    exact or_congr (SetLike.ext_iff.mp u x) (SetLike.ext_iff.mp hWsat x)
  obtain ⟨_,_,hf',he'⟩ := coprod_inl_open_closed N W.toScheme
  have hqi : E.Equivariant R (q ≫ i) := by
    intro P r u v h; simpa only [Category.assoc] using hI (hq h)
  have eqi : (q ≫ i) ≫ p' ≫ z = q ≫ p ≫ y := by
    rw [Category.assoc,← Category.assoc i,ei,epj]
  obtain ⟨K,_,_,fin,et,sur,A',hA',incl,_⟩ := hqi.complete eqi
  let q' := coprod.desc (q ≫ i) K.ι
  let k : V ⟶ V ⨿ K.toScheme := coprod.inl
  have ek : k ≫ q' = q ≫ i := coprod.inl_desc ..
  have ev : k ≫ q' ≫ p' ≫ z = q ≫ p ≫ y := by rw [← Category.assoc,ek,eqi]
  obtain ⟨hl,dom,inv,overMap⟩ := incl.open_image ev hL hInv
    (show g ≫ t = L.ι ≫ q ≫ p ≫ y by simpa only [Category.assoc] using hgπ)
  refine ⟨_,p',m',hm',c',hc',R,hR,_,sat,dense,iso,_,q',fin,et,sur,A',hA',
    k ''ᵁ L,hl,hn.image k,?_,T,t,hsm,hint,hgi,e,hdim,hsec,_,dom,?_,inv⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨u,hu,hux⟩ : x.val ∈ k '' (L : Set V) := x.property
    change (q' ≫ p') x.val ∈ (↑(j ''ᵁ O ⊔ W) : Set Z)
    rw [← hux,← Scheme.Hom.comp_apply,← Category.assoc,ek,Category.assoc,ei]
    exact Or.inl ⟨p (q u),hr ⟨⟨u,hu⟩,rfl⟩,rfl⟩
  · simpa only [Category.assoc] using overMap

#print axioms extend_cert
end Positive.Whole.Component51
end
