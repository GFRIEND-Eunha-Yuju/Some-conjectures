import TestComponent51Tower
import WholeNormalExtension
import WholeCoverSaturation

/-! # Normal refinement of an arithmetic stage over its field of definition

Normalize in the inverse image of the fixed smooth open. This works even
when the modification itself is not affine, reduced, smooth or irreducible.
No monomorphism property is imposed on its pair of coordinates. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
open Positive.TheoremSix.Isolated
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.AtlasAction.ArithmeticStage
variable {S Z : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]
  [GroupoidLaws D] [IsAffine Z] {A : AtlasAction D a z}

/-- The new projection is finite and surjective over the given stage and
projective over the arithmetic node. Both projections are equivariant. -/
theorem normal_refinement (M : ArithmeticStage A) :
    ∃ (L : ArithmeticStage A) (q : L.X ⟶ M.X), nnNormal L.X ∧ IsFinite q ∧
      Surjective q ∧ q ≫ M.p = L.p ∧ L.B.Equivariant M.B q := by
  have := IsProjective.isProper M.p
  have := LocallyOfFiniteType.isLocallyNoetherian (M.p ≫ z)
  let U := M.p ⁻¹ᵁ z.smoothLocus
  have st : M.B.Saturated U := Equivariant.saturated_preimage M.eqv A.smooth_saturated
  have : Smooth (z.smoothLocus.ι ≫ z) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have : Smooth (U.ι ≫ M.p ≫ z) := by
    dsimp only [U]; rw [← morphismRestrict_ι_assoc]; infer_instance
  have : IsDominant U.ι := ⟨by rw [DenseRange,U.range_ι]; exact M.dense⟩
  let q := U.ι.fromNormalization
  have hf : IsFinite q := nf_fromNormalization U.ι (M.p ≫ z)
  have hn : nnNormal U.ι.normalization := nn_normalization (M.p ≫ z) U.ι
  have : AlgebraicGeometry.IsReduced U.ι.normalization := by
    refine @isReduced_of_isReduced_stalk U.ι.normalization fun x ↦ ?_
    have : IsDomain (U.ι.normalization.presheaf.stalk x) := (hn x).1
    infer_instance
  have : IsDominant (U.ι.toNormalization ≫ q) := by
    unfold q; rw [Scheme.Hom.toNormalization_fromNormalization]; infer_instance
  have := IsDominant.of_comp U.ι.toNormalization q
  have hdown : (M.B.restrict st).Equivariant M.B (U.ι.toNormalization ≫ q) := by
    unfold q; rw [Scheme.Hom.toNormalization_fromNormalization]; exact M.B.restrict_equivariant st
  obtain ⟨H,⟨hH,_⟩,_⟩ := Etale50.extend M.B q U.ι.toNormalization (M.B.restrict st)
    (IntegralLLP.toNormalization U.ι) hdown
  have := IsProjective.isQuasiProjective M.p
  obtain ⟨_,ha⟩ := IsProjective.exists_isAmple M.p
  have qp := (ha.pull_affine q).isQuasiProjective (q ≫ M.p)
  have hp : IsProjective (q ≫ M.p) := (isProjective_iff _).mpr ⟨qp,inferInstance⟩
  have hi : IsIso ((q ≫ M.p) ∣_ z.smoothLocus) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (norm_open_restrict U) inferInstance
  have hd : Dense (((q ≫ M.p) ⁻¹ᵁ z.smoothLocus : U.ι.normalization.Opens) : Set U.ι.normalization) := by
    apply U.ι.toNormalization.denseRange.mono
    rintro _ ⟨x,rfl⟩
    change (U.ι.toNormalization ≫ U.ι.fromNormalization) x ∈ U
    rw [Scheme.Hom.toNormalization_fromNormalization]; exact x.property
  obtain ⟨B,hB⟩ : ∃ B : AtlasAction D ((q ≫ M.p) ≫ a) ((q ≫ M.p) ≫ z),
      B.Equivariant M.B q := by
    rw [Category.assoc,Category.assoc]; exact ⟨H,hH⟩
  have e : B.Equivariant A (q ≫ M.p) := by
    intro P r x y c
    simpa only [Category.assoc] using M.eqv (hB c)
  exact ⟨⟨_,q ≫ M.p,B,e,hd⟩,q,hn,hf,by infer_instance,rfl,hB⟩

#print axioms normal_refinement
end Positive.Whole.AtlasAction.ArithmeticStage
end
