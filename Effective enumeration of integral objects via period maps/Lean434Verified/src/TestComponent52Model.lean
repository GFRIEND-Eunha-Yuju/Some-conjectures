import TestComponent52Field

/-! # From isolated singularities to an arithmetic normal comparison

The arithmetic action lives on a refinement, not necessarily on the resolution.
The extension is fixed before the resolution, and works for every such model. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Q478.Res.Glue
open Positive.TheoremSix.Isolated
namespace Positive.Whole.AtlasAction.ArithmeticStage
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {X S : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
  {K : IntermediateField ℚ ℂ} [NumberField K] {D : Atlas S} [GroupoidLaws D] [QuasiCompact D.t]
  {a : X ⟶ D.U} {π : X ⟶ Sp K} [LocallyOfFiniteType π] [IsAffineHom π]
  {b : Sp K ⟶ S} (A : AtlasAction D a π) (e : π ≫ b = a ≫ D.p)

include e in
theorem normal_dominates (hf : (closedPoints X \ (π.smoothLocus : Set X)).Finite) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ {Y : Scheme.{0}} (u : Y ⟶ X) (πF : Y ⟶ Sp F) [LocallyOfFiniteType πF]
        (sq : IsPullback u πF π (Sp.map (IntermediateField.inclusion h).toRingHom))
        {Z : Scheme.{0}} (p : Z ⟶ Y) [IsProjective p] [IsIso (p ∣_ πF.smoothLocus)],
        ∃ (L : ArithmeticStage (A.baseChange sq)) (m : L.X ⟶ Z), nnNormal L.X ∧ m ≫ p = L.p := by
  obtain ⟨F,hF,h,sp⟩ := split_after_extension a hf
  refine ⟨F,hF,h,?_⟩
  intro Y u πF _ sq Z p _ _
  obtain ⟨hf',hs⟩ := sp u πF sq
  have := isReduced_field_baseChange sq
  have : IsAffineHom πF := MorphismProperty.of_isPullback (P := @IsAffineHom) sq inferInstance
  have : IsAffine Y := isAffine_of_isAffineHom πF
  have ec : πF ≫ Sp.map (IntermediateField.inclusion h).toRingHom ≫ b = (u ≫ a) ≫ D.p := by
    rw [← Category.assoc,← sq.w,Category.assoc,e,Category.assoc]
  obtain ⟨M,f,hf⟩ := dominates_of_split (A.baseChange sq) ec hf' hs p
  obtain ⟨L,q,hn,_,_,hq,_⟩ := M.normal_refinement
  exact ⟨L,q ≫ f,hn,by rw [Category.assoc,hf,hq]⟩

include e in
theorem arithmetic_resolution (hf : (closedPoints X \ (π.smoothLocus : Set X)).Finite) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ {Y : Scheme.{0}} (u : Y ⟶ X) (πF : Y ⟶ Sp F) [LocallyOfFiniteType πF]
        (sq : IsPullback u πF π (Sp.map (IntermediateField.inclusion h).toRingHom)),
        ∃ (P : Resolution.Model (πF.smoothLocus.ι ≫ πF)) (p : P.Y ⟶ Y)
          (L : ArithmeticStage (A.baseChange sq)) (m : L.X ⟶ P.Y),
          P.Resolves πF.smoothLocus.ι πF p ∧ Surjective p ∧ nnNormal L.X ∧ m ≫ p = L.p := by
  obtain ⟨F,hF,h,dom⟩ := normal_dominates A e hf
  refine ⟨F,hF,h,?_⟩
  intro Y u πF _ sq
  have := isReduced_field_baseChange sq
  have : IsAffineHom πF := MorphismProperty.of_isPullback (P := @IsAffineHom) sq inferInstance
  have : IsAffine Y := isAffine_of_isAffineHom πF
  have : IsQuasiProjective πF := IsQuasiProjective.of_affine _
  let O := πF.smoothLocus
  have hs : Smooth (O.ι ≫ πF) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have hd : DenseRange O.ι := by rw [DenseRange,O.range_ι]; exact πF.dense_smoothLocus_of_perfectField
  obtain ⟨P,p,hp,sur⟩ := resolve_open O.ι πF hs hd
  have := hp.projective
  have : IsIso (p ∣_ O) := by
    have k := (isIso_iff_range_subset_isoLocus hp.isPullback).mp (by infer_instance)
    rw [O.range_ι] at k
    exact isIso_restrict_iff.mpr k
  obtain ⟨L,m,hn,hm⟩ := dom u πF sq p
  exact ⟨P,p,L,m,hp,sur,hn,hm⟩

#print axioms normal_dominates
#print axioms arithmetic_resolution
end Positive.Whole.AtlasAction.ArithmeticStage
end
