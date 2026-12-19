import TestKlt56Open
import TestEtale53Scheme

/-! # The finite detector is unramified and flat over the whole smooth locus -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 1800000
namespace Positive.TheoremSix.Klt56
variable {X I A : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

private theorem local_etale (σ : X ⟶ Sp ℂ) [LocallyOfFiniteType σ] (hn : nnNormal X)
    (ha : nnNormal A) (r : A ⟶ X) [IsFinite r] (ho : UniversallyOpen r)
    (hd : UniversallyOpen (pullback.diagonal r)) : Etale r := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Etale)
  intro x
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : X.Opens)) (x := x) trivial
  have : IsAffine U.toScheme := hu
  let τ := U.ι ≫ σ
  have : IsAffineHom τ := by unfold τ; infer_instance
  have : IsSFT τ := ⟨⟩
  let f := r ∣_ U
  have : IsSFT (f ≫ τ) := ⟨⟩
  let T : SchFT ℂ := ⟨_,τ⟩
  let B : SchFT ℂ := ⟨_,f ≫ τ⟩
  let q : B ⟶ T := ⟨f,rfl⟩
  have sq := (isPullback_morphismRestrict r U).flip
  exact ⟨U,hx,Etale53.etale_of_open_diagonal (Active.nnNormal_of_open U.ι hn)
    (Active.nnNormal_of_open (r ⁻¹ᵁ U).ι ha) q (of_isPullback (P := @UniversallyOpen) sq ho)
    (of_isPullback (P := MorphismProperty.diagonal (@UniversallyOpen)) sq hd)⟩

/-- The finite factor of any finite étale map on a resolution of a normal
base is étale on the smooth locus, even where the resolution is not an
isomorphism. No surjectivity of the map on the resolution is needed. -/
theorem detector_etale (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (e : A ⟶ P.Y) [IsFinite e] [Etale e] :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    Etale ((e ≫ p).fromNormalization ∣_ π.smoothLocus) := by
  have := hp.projective
  have := IsProjective.isProper p
  let g := e ≫ p
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite g.fromNormalization := Positive.Whole.nf_fromNormalization g π
  have hb := KltGerm.normal_of_proper_smooth π g
  obtain ⟨ho,hdiag⟩ := smooth_open hp hd hn e
  exact local_etale (π.smoothLocus.ι ≫ π) (Active.nnNormal_of_open π.smoothLocus.ι hn)
    (Active.nnNormal_of_open (g.fromNormalization ⁻¹ᵁ π.smoothLocus).ι hb) _ ho hdiag

#print axioms detector_etale
end Positive.TheoremSix.Klt56
