import TestSplit54Action

/-! # Normalization with action, and the exact open it preserves

Use the relative normalization in the intrinsic smooth locus. The finite
birational map this gives is an isomorphism on *every* normal open, not
merely on the chosen smooth locus. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated Strict46
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split54
open AtlasAction
variable {S T N Z : Scheme.{0}} {D : Atlas S} {k : Type} [Field k]

/-- A birational morphism pulls dense opens back to dense opens, even when
    the schemes have several irreducible components. -/
theorem birat_dense {n : N ⟶ T} (hb : Birat n) {U : T.Opens} (d : Dense (U : Set T)) :
    Dense ((n ⁻¹ᵁ U : N.Opens) : Set N) := by
  obtain ⟨Y,j,hj,dj,ho,_⟩ := hb
  have dd := d.preimage (j ≫ n).isOpenMap
  apply (j.denseRange.comp (f := (Subtype.val : ↥((j ≫ n) ⁻¹' (U : Set T)) → _))
    dd.denseRange_val j.continuous).mono
  rintro _ ⟨x,rfl⟩
  exact x.property

/-- Finite birational rigidity on all opens, with the converse. -/
theorem normal_iff_restrict [IsLocallyNoetherian T] {n : N ⟶ T} [IsFinite n]
    (hn : nnNormal N) (hb : Birat n) (U : T.Opens) :
    IsIso (n ∣_ U) ↔ nnNormal U.toScheme := by
  constructor
  · intro hi
    exact nnNormal_of_open (inv (n ∣_ U) ≫ (n ⁻¹ᵁ U).ι) hn
  · intro hu
    have : AlgebraicGeometry.IsReduced N := by
      refine @isReduced_of_isReduced_stalk N fun x ↦ ?_
      have : IsDomain (N.presheaf.stalk x) := (hn x).1
      infer_instance
    have hk := birat_change (isPullback_morphismRestrict n U).flip hb U.ι.isOpenMap (n ⁻¹ᵁ U).ι.isOpenMap
    exact Q478.TheoremSeven.iso_of_finite_birational_normal (n ∣_ U) hu (over_id hk)

/-- Detecting unchanged opens on the node itself, not on the ambient scheme. -/
theorem normal_iff_comp [IsLocallyNoetherian T] {n : N ⟶ T} [IsFinite n]
    (hn : nnNormal N) (hb : Birat n) (q : T ⟶ Z) (O : Z.Opens) [IsIso (q ∣_ O)] :
    IsIso ((n ≫ q) ∣_ O) ↔ nnNormal O.toScheme := by
  rw [morphismRestrict_comp,isIso_comp_right_iff,normal_iff_restrict hn hb]
  exact ⟨nnNormal_of_open (inv (q ∣_ O)),nnNormal_of_open (q ∣_ O)⟩

/-- For a quasi-projective node the composite is projective in OAI's
    sense (an embedding into a finite *trivial* projective space). -/
theorem projective_comp_finite (z : Z ⟶ Sp k) [IsQuasiProjective z] (q : T ⟶ Z)
    [IsProjective q] (n : N ⟶ T) [IsFinite n] : IsProjective (n ≫ q) := by
  have := IsProjective.isQuasiProjective q
  have := IsProjective.isProper q
  have := IsQuasiProjective.comp q z
  obtain ⟨_,ha⟩ := IsQuasiProjective.exists_isAmple (q ≫ z)
  have := IsQuasiProjective.locallyOfFiniteType z
  have := IsQuasiProjective.isSeparated z
  have := (ha.pull_affine n).isQuasiProjective ((n ≫ q) ≫ z)
  exact (isProjective_iff _).mpr ⟨IsQuasiProjective.of_comp _ z,inferInstance⟩

variable [GroupoidLaws D] {c : T ⟶ D.U} {z : T ⟶ Sp k} [LocallyOfFiniteType z]

/-- The intrinsic smooth open is saturated for an arbitrary étale groupoid. -/
theorem smooth_sat [PerfectField k] (C : AtlasAction D c z) : C.Saturated z.smoothLocus := by
  have := C.source_etale
  unfold AtlasAction.Saturated
  rw [etale_smooth_preimage_of_perfectField,etale_smooth_preimage_of_perfectField]
  simp only [C.over]

/-- Actual normalization of a reduced scheme with an action; the arrow to
    the original scheme is finite, surjective, birational and equivariant. -/
theorem normalization_action [CharZero k] [AlgebraicGeometry.IsReduced T]
    (C : AtlasAction D c z) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian z
    let U := z.smoothLocus
    let n := U.ι.fromNormalization
    nnNormal U.ι.normalization ∧ IsFinite n ∧ Surjective n ∧ Birat n ∧
      ∃ E : AtlasAction D (n ≫ c) (n ≫ z), E.Equivariant C n := by
  have := LocallyOfFiniteType.isLocallyNoetherian z
  let U := z.smoothLocus
  have sm : Smooth (U.ι ≫ z) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have d : Dense (U : Set T) := z.dense_smoothLocus_of_perfectField
  have : IsDominant U.ι := ⟨by rw [DenseRange,U.range_ι]; exact d⟩
  let n := U.ι.fromNormalization
  have hf : IsFinite n := Whole.nf_fromNormalization U.ι z
  have hn : nnNormal U.ι.normalization := Whole.nn_normalization z U.ι
  have : AlgebraicGeometry.IsReduced U.ι.normalization := by
    refine @isReduced_of_isReduced_stalk U.ι.normalization fun x ↦ ?_
    have : IsDomain (U.ι.normalization.presheaf.stalk x) := (hn x).1
    infer_instance
  have hi := norm_open_restrict U
  have sur : Surjective n := surj_of_iso n d
  have hb : Birat n := by
    have di : IsDominant (n ⁻¹ᵁ U).ι := by
      constructor
      rw [DenseRange,(n ⁻¹ᵁ U).range_ι]
      apply U.ι.toNormalization.denseRange.mono
      rintro _ ⟨x,rfl⟩
      change (U.ι.toNormalization ≫ U.ι.fromNormalization) x ∈ U
      rw [Scheme.Hom.toNormalization_fromNormalization]; exact x.property
    refine ⟨_,(n ⁻¹ᵁ U).ι,inferInstance,di,?_,?_⟩ <;>
      rw [← morphismRestrict_ι] <;> infer_instance
  have st : C.Saturated U := smooth_sat C
  have down : (C.restrict st).Equivariant C (U.ι.toNormalization ≫ n) := by
    unfold n; rw [Scheme.Hom.toNormalization_fromNormalization]; exact C.restrict_equivariant st
  obtain ⟨E,⟨he,_⟩,_⟩ := Etale50.extend C n U.ι.toNormalization (C.restrict st)
    (IntegralLLP.toNormalization U.ι) down
  exact ⟨hn,hf,sur,hb,E,he⟩

end Positive.Whole.Split54
end
