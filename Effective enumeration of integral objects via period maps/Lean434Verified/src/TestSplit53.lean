import TestComponent52Isolated
import SevenPaperExact

/-! # Composition and descent for modifications over the smooth locus

The normal equivariant model and the smooth model need not coincide.
In particular a boundary with normal crossings on an intermediate model
is not assumed to have normal crossings over the original node. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open AtlasAction AtlasAction.ArithmeticStage
variable {S Z X Y M : Scheme.{0}} {D : Atlas S} {K F : IntermediateField ℚ ℂ}

/-- Modifications over successive smooth loci compose. The inverse image of
    the first smooth locus need only be contained in the second one. -/
theorem compose_modifications (z : Z ⟶ Sp K) [LocallyOfFiniteType z]
    (q : Y ⟶ Z) [LocallyOfFiniteType q] [IsIso (q ∣_ z.smoothLocus)]
    (dq : Dense ((q ⁻¹ᵁ z.smoothLocus : Y.Opens) : Set Y))
    (p : M ⟶ Y) [IsIso (p ∣_ (q ≫ z).smoothLocus)]
    (dp : Dense ((p ⁻¹ᵁ (q ≫ z).smoothLocus : M.Opens) : Set M)) :
    IsIso ((p ≫ q) ∣_ z.smoothLocus) ∧
      Dense (((p ≫ q) ⁻¹ᵁ z.smoothLocus : M.Opens) : Set M) := by
  let V := q ⁻¹ᵁ z.smoothLocus
  have : Smooth (z.smoothLocus.ι ≫ z) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have sm : Smooth (V.ι ≫ q ≫ z) := by
    dsimp only [V]; rw [← morphismRestrict_ι_assoc]; infer_instance
  have sub : (V : Set Y) ⊆ (q ≫ z).smoothLocus := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq] at sm
    intro x hx
    show (⟨x,hx⟩ : V) ∈ V.ι ⁻¹ᵁ (q ≫ z).smoothLocus
    rw [sm]; trivial
  have ip : IsIso (p ∣_ V) := isIso_restrict_iff.mpr
    (sub.trans (isIso_restrict_iff.mp (inferInstanceAs (IsIso (p ∣_ (q ≫ z).smoothLocus)))))
  constructor
  · rw [morphismRestrict_comp]; exact IsIso.comp_isIso' ip inferInstance
  let W := p ⁻¹ᵁ (q ≫ z).smoothLocus
  have dw : DenseRange W.ι := by rw [DenseRange,W.range_ι]; exact dp
  have : IsOpenImmersion (W.ι ≫ p) := by rw [← morphismRestrict_ι]; infer_instance
  have hd : Dense ((W.ι ≫ p) ⁻¹' (V : Set Y)) := dq.preimage (W.ι ≫ p).isOpenMap
  apply (dw.comp (f := (Subtype.val : ↥((W.ι ≫ p) ⁻¹' (V : Set Y)) → _))
    hd.denseRange_val W.ι.continuous).mono
  rintro _ ⟨y,rfl⟩
  exact y.property

variable {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z] {A : AtlasAction D a z}

/-- Compatibility of the equivariant projection with a second base change. -/
theorem stage_baseChange (N : ArithmeticStage A) {i : Sp F ⟶ Sp K} {v : X ⟶ Z} {y : X ⟶ Sp F}
    (s : IsPullback v y z i) {w : Y ⟶ N.X} {q : Y ⟶ X} (sn : IsPullback w q N.p v) :
    (N.B.baseChange (sn.paste_vert s)).Equivariant (A.baseChange s) q := by
  intro T r x t ht
  apply (A.carries_baseChange_iff s).mpr
  obtain ⟨c,hb⟩ := (N.B.carries_baseChange_iff (sn.paste_vert s)).mp ht
  constructor
  · simpa only [Category.assoc,sn.w] using N.eqv c
  · simpa only [Category.assoc] using hb

/-- The two conditions on a modification are preserved by extension of scalars. -/
theorem modification_fibre {k k' : Type} [Field k] [Field k'] {σ : k →+* k'}
    {f : Z ⟶ Sp k} {y : X ⟶ Sp k'} [LocallyOfFiniteType f] [LocallyOfFiniteType y]
    {v : X ⟶ Z} (s : IsPullback v y f (Sp.map σ)) {p : M ⟶ Z}
    {w : Y ⟶ M} {q : Y ⟶ X} (sn : IsPullback w q p v) [IsIso (p ∣_ f.smoothLocus)]
    (dp : Dense ((p ⁻¹ᵁ f.smoothLocus : M.Opens) : Set M)) :
    IsIso (q ∣_ y.smoothLocus) ∧ Dense ((q ⁻¹ᵁ y.smoothLocus : Y.Opens) : Set Y) := by
  have eo := smoothLocus_field_pullback s
  have dq := modification_dense_baseChange (O := p ⁻¹ᵁ f.smoothLocus) (sn.paste_vert s) dp
  rw [← Scheme.Hom.comp_preimage,sn.w,Scheme.Hom.comp_preimage,eo] at dq
  have ip : IsIso (p ∣_ f.smoothLocus) := inferInstance
  have hi := modification_isIso_baseChange sn ip
  rw [eo] at hi
  exact ⟨hi,dq⟩

/-- Transfer an equivariant normal comparison through an earlier equivariant
    modification. Neither the first model nor the equivariant model must be smooth. -/
theorem compose_comparison {q : Y ⟶ Z} [IsProjective q] [LocallyOfFiniteType q]
    [IsIso (q ∣_ z.smoothLocus)] (dq : Dense ((q ⁻¹ᵁ z.smoothLocus : Y.Opens) : Set Y))
    {c : Y ⟶ D.U} {B : AtlasAction D c (q ≫ z)} (eqv : B.Equivariant A q)
    {p : M ⟶ Y} (L : ArithmeticStage B) (hn : nnNormal L.X) {m : L.X ⟶ M} (hm : m ≫ p = L.p) :
    ∃ (H : ArithmeticStage A) (k : H.X ⟶ M), nnNormal H.X ∧ k ≫ p ≫ q = H.p := by
  obtain ⟨iso,dense⟩ := compose_modifications z q dq L.p L.dense
  have := IsProjective.comp L.p q
  obtain ⟨C,hC⟩ : ∃ C : AtlasAction D ((L.p ≫ q) ≫ a) ((L.p ≫ q) ≫ z),
      C.Equivariant B L.p := by
    rw [Category.assoc,Category.assoc,eqv.anchor]; exact ⟨L.B,L.eqv⟩
  have he : C.Equivariant A (L.p ≫ q) := by
    intro T r x t ht
    simpa only [Category.assoc] using eqv (hC ht)
  exact ⟨⟨_,L.p ≫ q,C,he,dense⟩,m,hn,by rw [← Category.assoc,hm]⟩

variable [GroupoidLaws D] [AlgebraicGeometry.IsReduced Z] [NumberField K] [IsAffineHom z]
  [QuasiCompact D.t] {b : Sp K ⟶ S}

/-- A finite equivariant first stage suffices if it has isolated singularities.
    The extension and the comparison work in arbitrary dimension. -/
theorem arithmetic_after_finite (e : z ≫ b = a ≫ D.p) (N : ArithmeticStage A)
    [IsFinite N.p] (hn : nnNormal N.X)
    (hf : (closedPoints N.X \ ((N.p ≫ z).smoothLocus : Set N.X)).Finite) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ {Y : Scheme.{0}} (v : Y ⟶ Z) (y : Y ⟶ Sp F) [LocallyOfFiniteType y]
        (s : IsPullback v y z (Sp.map (IntermediateField.inclusion h).toRingHom)),
        ∃ (M : Scheme.{0}) (r : M ⟶ Y) (L : ArithmeticStage (A.baseChange s)) (m : L.X ⟶ M),
          IsProjective r ∧ Surjective r ∧ IsIso (r ∣_ y.smoothLocus) ∧
          Dense ((r ⁻¹ᵁ y.smoothLocus : M.Opens) : Set M) ∧ Smooth (r ≫ y) ∧
          nnNormal L.X ∧ m ≫ r = L.p := by
  have : AlgebraicGeometry.IsReduced N.X := by
    refine @isReduced_of_isReduced_stalk N.X fun x ↦ ?_
    have : IsDomain (N.X.presheaf.stalk x) := (hn x).1
    infer_instance
  have en : (N.p ≫ z) ≫ b = (N.p ≫ a) ≫ D.p := by rw [Category.assoc,e,Category.assoc]
  obtain ⟨F,hF,h,res⟩ := arithmetic_resolution N.B en hf
  refine ⟨F,hF,h,?_⟩
  intro Y v y _ s
  let w := pullback.fst N.p v
  let q := pullback.snd N.p v
  have sn : IsPullback w q N.p v := IsPullback.of_hasPullback N.p v
  have sq := sn.paste_vert s
  have := MorphismProperty.of_isPullback (P := @IsProjective) sn N.proj
  have := MorphismProperty.of_isPullback (P := @Surjective) sn N.surj
  have := IsProjective.isProper q
  obtain ⟨iq,dq⟩ := modification_fibre s sn N.dense
  obtain ⟨P,p,L,m,hp,sur,nL,hm⟩ := res w (q ≫ y) sq
  have := hp.projective
  have ip : IsIso (p ∣_ (q ≫ y).smoothLocus) := by
    have k := (isIso_iff_range_subset_isoLocus hp.isPullback).mp (by infer_instance)
    rw [(q ≫ y).smoothLocus.range_ι] at k
    exact isIso_restrict_iff.mpr k
  have dp : Dense ((p ⁻¹ᵁ (q ≫ y).smoothLocus : P.Y.Opens) : Set P.Y) := by
    apply P.dense.mono
    rintro _ ⟨x,rfl⟩
    change (P.j ≫ p) x ∈ (q ≫ y).smoothLocus
    rw [hp.comm]; exact x.property
  obtain ⟨ir,dr⟩ := compose_modifications y q dq p dp
  obtain ⟨H,k,nH,hk⟩ := compose_comparison dq (stage_baseChange N s sn) L nL hm
  exact ⟨_,p ≫ q,H,k,IsProjective.comp p q,inferInstance,ir,dr,
    by rw [Category.assoc,hp.over]; infer_instance,nH,hk⟩

/-- No finiteness of the singular locus of the original node, no normality,
    and no assumption on its components. Only the dimension of the node matters. -/
theorem arithmetic_surface (A : AtlasAction D a z) (e : z ≫ b = a ≫ D.p)
    (hd : topologicalKrullDim Z ≤ 2) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ {Y : Scheme.{0}} (v : Y ⟶ Z) (y : Y ⟶ Sp F) [LocallyOfFiniteType y]
        (s : IsPullback v y z (Sp.map (IntermediateField.inclusion h).toRingHom)),
        ∃ (M : Scheme.{0}) (r : M ⟶ Y) (L : ArithmeticStage (A.baseChange s)) (m : L.X ⟶ M),
          IsProjective r ∧ Surjective r ∧ IsIso (r ∣_ y.smoothLocus) ∧
          Dense ((r ⁻¹ᵁ y.smoothLocus : M.Opens) : Set M) ∧ Smooth (r ≫ y) ∧
          nnNormal L.X ∧ m ≫ r = L.p := by
  have : IsAffine Z := isAffine_of_isAffineHom z
  obtain ⟨N,q,hn,hq,_,eq,_⟩ := (start A).normal_refinement
  have : IsFinite N.p := by
    have : IsFinite (start A).p := by change IsFinite (𝟙 Z); infer_instance
    rw [← eq]; infer_instance
  have d := N.p.dim_le_of_locallyQuasiFinite.trans hd
  have fin := (Q478.TheoremSeven.isolated_of_normal_surface (N.p ≫ z) hn d).1
  exact arithmetic_after_finite e N hn (fin.subset fun _ hx ↦ hx.2)

end Positive.Whole.Split53
end
