import TestOrbit49Refine
import ResolutionFinite

/-! # The actual image of a projective comparison

On the modification being dominated we allow extra vertical components.
The comparison hits exactly the closure of the inverse image of the open;
in particular it is onto for resolutions. -/
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive.TheoremSix Q478.Res.Glue
namespace Positive.Whole.IsolatedCentre
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Finitely many missing closed points suffice on a Jacobson base. -/
theorem closed_complement {T : Type*} [TopologicalSpace T] [JacobsonSpace T]
    {U : Set T} (hu : IsOpen U) (hf : (closedPoints T \ U).Finite) :
    Uᶜ.Finite ∧ ∀ x ∉ U, IsClosed {x} := by
  have he := hu.isClosed_compl.isClosedEmbedding_subtypeVal
  have := JacobsonSpace.of_isClosedEmbedding he
  have hfin : (closedPoints ↥Uᶜ).Finite := by
    rw [← he.preimage_closedPoints]
    refine Set.Finite.of_injOn ?_ he.injective.injOn hf
    exact fun y hy ↦ ⟨hy,y.property⟩
  have := JacobsonSpace.discreteTopology hfin
  have hc (x : T) (hx : x ∉ U) : IsClosed {x} := by
    simpa only [image_singleton] using he.isClosedMap _ (isClosed_discrete ({⟨x,hx⟩} : Set ↥Uᶜ))
  exact ⟨hf.subset (fun x hx ↦ ⟨hc x hx,hx⟩),hc⟩

variable {X Y Z : Scheme.{0}} {O : X.Opens}

theorem range_section (p : Y ⟶ X) [IsIso (p ∣_ O)] :
    range (sectionOver p O) = p ⁻¹' (O : Set X) := by
  have e : range (sectionOver p O) = p ⁻¹' range O.ι := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      Scheme.image_preimage_eq_of_isPullback (sectionOver_cartesian p O).flip Set.univ
  rwa [O.range_ι] at e

/-- Schematic density, not an assumption on exceptional fibres, supplies
both reducedness and ordinary density on the new source. -/
theorem source_geometry [AlgebraicGeometry.IsReduced X] [QuasiCompact O.ι]
    (hd : Dense (O : Set X)) (K : X.IdealSheafData) [IsProjective K.π] [IsIso (K.π ∣_ O)] :
    AlgebraicGeometry.IsReduced K.blowup ∧ Dense (K.π ⁻¹' (O : Set X)) ∧ Surjective K.π := by
  have := isReduced_of_isOpenImmersion O.ι
  have hi : DenseRange O.ι := by rwa [DenseRange,O.range_ι]
  have := Incidence49.blowup_dense K.isBlowup_π hi (sectionOver_cartesian K.π O)
  have : QuasiCompact (sectionOver K.π O) := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (sectionOver_cartesian K.π O).flip inferInstance
  refine ⟨IsSchemeTheoreticallyDominant.isReduced (sectionOver K.π O),?_,?_⟩
  · rw [← range_section K.π]
    exact IsDominant.denseRange (f := sectionOver K.π O)
  · have := IsProjective.isProper K.π
    have : IsDominant (sectionOver K.π O ≫ K.π) := by
      rw [(sectionOver_cartesian K.π O).w,Category.id_comp]; exact ⟨hi⟩
    have := IsDominant.of_comp (sectionOver K.π O) K.π
    infer_instance

/-- No extra component can be created or reached by the comparison. -/
theorem comparison_image {q : Z ⟶ X} [IsProjective q] [IsIso (q ∣_ O)]
    (hd : Dense (q ⁻¹' (O : Set X))) {p : Y ⟶ X} [IsProjective p] [IsIso (p ∣_ O)]
    (r : Z ⟶ Y) (hr : r ≫ p = q) :
    IsProjective r ∧ range r = closure (p ⁻¹' (O : Set X)) ∧
      (Surjective r ↔ Dense (p ⁻¹' (O : Set X))) := by
  have h : IsProjective r := (IsProjective.comp_iff r p).mp (by rw [hr]; infer_instance)
  have := IsProjective.isProper r
  have e : range r = closure (p ⁻¹' (O : Set X)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      have k : q ⁻¹' (O : Set X) ⊆ r ⁻¹' closure (p ⁻¹' (O : Set X)) := by
        intro w hw
        apply subset_closure
        change (r ≫ p) w ∈ O
        rwa [hr]
      exact (closure_minimal k (isClosed_closure.preimage r.continuous)) (hd z)
    · apply closure_minimal _ r.isClosedMap.isClosed_range
      rw [← range_section p, ← section_comp (O := O) hr]
      rintro _ ⟨z,rfl⟩
      exact ⟨_,rfl⟩
  refine ⟨h,e,⟨fun sur y ↦ ?_,fun d ↦ ?_⟩⟩
  · rw [← e]; exact r.surjective y
  · constructor
    intro y
    change y ∈ range r
    rw [e]; exact d y

#print axioms closed_complement
#print axioms source_geometry
#print axioms comparison_image
end
end Positive.Whole.IsolatedCentre
