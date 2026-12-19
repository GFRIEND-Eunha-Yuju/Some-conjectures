import TestComponent52Model

/-! # Complexification of the chosen arithmetic resolution

No geometrically irreducible boundary, SNC presentation or action on the
resolution is needed. The comparison is an ordinary map over the node. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Q478.Res.Glue
namespace Positive.Whole.AtlasAction.ArithmeticStage
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S Z X Y : Scheme.{0}} {K F : IntermediateField ℚ ℂ} {D : Atlas S}
  {a : Z ⟶ D.U} {z : Z ⟶ Sp K} {u : X ⟶ Z}

theorem certificate_trans {h : K ≤ F} {π : X ⟶ Sp F}
    (sq : IsPullback u π z (Sp.map (IntermediateField.inclusion h).toRingHom))
    (c : HasAtlasCertificate D (u ≫ a) π) : HasAtlasCertificate D a z := by
  obtain ⟨L,hL,i,T,v,t,st,A,hA⟩ := c
  have sc := st.paste_horiz sq
  rw [← Sp.map_comp] at sc
  refine ⟨L,hL,h.trans i,T,v ≫ u,t,sc,?_⟩
  rw [Category.assoc]
  exact ⟨A,hA⟩

variable [LocallyOfFiniteType z] {σ : K →+* ℂ} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
  {P : Resolution.Model (z.smoothLocus.ι ≫ z)} {p : P.Y ⟶ Z} {v : Y ⟶ P.Y} {r : Y ⟶ X}

theorem resolution_fibre (sz : IsPullback u π z (Sp.map σ))
    (hp : P.Resolves z.smoothLocus.ι z p) (sr : IsPullback v r p u) :
    IsIso (r ∣_ π.smoothLocus) ∧ Dense ((r ⁻¹ᵁ π.smoothLocus : Y.Opens) : Set Y) ∧
      Smooth (r ≫ π) ∧ QuasiCompact (r ≫ π) ∧ IsProjective r := by
  have sc := sr.paste_vert sz
  rw [hp.over] at sc
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have sm := MorphismProperty.of_isPullback (P := @Smooth) sc (inferInstance : Smooth P.π)
  have qc := MorphismProperty.of_isPullback (P := @QuasiCompact) sc (inferInstance : QuasiCompact P.π)
  have proj := MorphismProperty.of_isPullback (P := @IsProjective) sr hp.projective
  have eq := smoothLocus_field_pullback sz
  have ip : IsIso (p ∣_ z.smoothLocus) := by
    have k := (isIso_iff_range_subset_isoLocus hp.isPullback).mp (by infer_instance)
    rw [z.smoothLocus.range_ι] at k
    exact isIso_restrict_iff.mpr k
  have hd : Dense ((p ⁻¹ᵁ z.smoothLocus : P.Y.Opens) : Set P.Y) := by
    apply P.dense.mono
    rintro _ ⟨x,rfl⟩
    change (P.j ≫ p) x ∈ z.smoothLocus
    rw [hp.comm]; exact x.property
  have dh := modification_dense_baseChange (O := p ⁻¹ᵁ z.smoothLocus) sc hd
  rw [← Scheme.Hom.comp_preimage,sr.w,Scheme.Hom.comp_preimage,eq] at dh
  have hi := modification_isIso_baseChange sr ip
  rw [eq] at hi
  exact ⟨hi,dh,sm,qc,proj⟩

#print axioms certificate_trans
#print axioms resolution_fibre
end Positive.Whole.AtlasAction.ArithmeticStage
end
