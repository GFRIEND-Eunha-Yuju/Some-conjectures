import TestProjective48Action
import TestStrict46Blowup
import WholeActionGroupoid
import WholeNormalSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split

/-! # Arithmetic towers of invariant blowups

We work over the field of definition, not on the set of complex points. The
reduced singular centre is invariant because both atlas legs are étale. The
whole tower keeps the *same* open of the original node, even when its
intermediate schemes are singular. No termination assertion is made. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive.TheoremSix.Isolated.Strict46
namespace Positive.Whole.AtlasAction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S Z N Y : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  {α : Z ⟶ D.U} {z : Z ⟶ Sp K} (A : AtlasAction D α z)
  {p : N ⟶ Z} {q : Y ⟶ N} {O : Z.Opens}

/-- All scheme-valued compatibilities, but no hypothesis on the exceptional fibres. -/
def Modified (O : Z.Opens) (p : N ⟶ Z) : Prop :=
  IsProjective p ∧ IsIso (p ∣_ O) ∧ ∃ B : AtlasAction D (p ≫ α) (p ≫ z), B.Equivariant A p

theorem initial (O : Z.Opens) : A.Modified O (𝟙 Z) := by
  refine ⟨IsProjective.of_isClosedImmersion _,inferInstance,?_⟩
  rw [Category.id_comp,Category.id_comp]
  refine ⟨A,?_⟩
  intro P r x y c
  simpa only [Category.comp_id] using c

/-- A centre away from the fixed open can be arbitrary, not necessarily smooth. -/
theorem modify [IsAffine Z] [IsProjective p] [IsIso (p ∣_ O)]
    (B : AtlasAction D (p ≫ α) (p ≫ z)) (e : B.Equivariant A p)
    {I : N.IdealSheafData} (b : I.IsBlowup q) (fg : I.FG) (hs : B.StableCentre I)
    (h : ∀ x ∈ p ⁻¹ᵁ O, x ∉ I.support) : A.Modified O (q ≫ p) := by
  refine ⟨b.isProjective_comp fg p,?_,?_⟩
  · rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (b.isIso_restrict _ h) inferInstance
  · obtain ⟨C,hC⟩ := B.blowup_action b hs
    rw [Category.assoc,Category.assoc]
    refine ⟨C,?_⟩
    intro P r x y c
    simpa only [Category.assoc] using e (hC c)

variable [GroupoidLaws D]

private theorem same_locus {X : Scheme.{0}} {u v : X ⟶ Sp K}
    [LocallyOfFinitePresentation u] [LocallyOfFinitePresentation v] (e : u = v) :
    u.smoothLocus = v.smoothLocus := by subst v; rfl

theorem smooth_saturated [LocallyOfFinitePresentation z] : A.Saturated z.smoothLocus := by
  have := A.source_etale
  unfold Saturated
  rw [etale_smooth_preimage_of_perfectField,etale_smooth_preimage_of_perfectField]
  exact same_locus A.over

theorem singular_stable [LocallyOfFinitePresentation z] :
    A.StableCentre (vanishingIdeal z.smoothLocus.compl) := by
  have := A.source_etale
  unfold StableCentre
  rw [reduced_comap,reduced_comap]
  apply congrArg vanishingIdeal
  ext x
  change A.act x ∉ z.smoothLocus ↔ (pullback.snd D.t α) x ∉ z.smoothLocus
  exact not_congr (show x ∈ A.act ⁻¹ᵁ z.smoothLocus ↔ x ∈ pullback.snd D.t α ⁻¹ᵁ z.smoothLocus from
    by rw [show A.act ⁻¹ᵁ z.smoothLocus = _ from A.smooth_saturated])

variable {A} [IsAffine Z] [LocallyOfFiniteType z]

theorem Modified.blow_singular (m : A.Modified O p) (ho : O ≤ z.smoothLocus)
    [LocallyOfFinitePresentation (p ≫ z)]
    (b : (vanishingIdeal (p ≫ z).smoothLocus.compl).IsBlowup q) : A.Modified O (q ≫ p) := by
  obtain ⟨hp,hi,B,e⟩ := m
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ z)
  refine A.modify B e b (fg _) B.singular_stable ?_
  intro x hx
  let V := p ⁻¹ᵁ O
  have : IsOpenImmersion (V.ι ≫ p) := by rw [← morphismRestrict_ι]; infer_instance
  let t : V.toScheme := ⟨x,hx⟩
  have h : V.ι t ∈ (p ≫ z).smoothLocus := by
    change t ∈ V.ι ⁻¹ᵁ (p ≫ z).smoothLocus
    rw [etale_smooth_preimage_of_perfectField,same_locus (Category.assoc V.ι p z).symm,
      ← etale_smooth_preimage_of_perfectField (V.ι ≫ p) z]
    exact ho hx
  change x ∉ ((vanishingIdeal (p ≫ z).smoothLocus.compl).support : Set N)
  rw [coe_support_vanishingIdeal]
  exact fun bad ↦ bad h

/-- The next arithmetic stage is an actual scheme and carries the lifted action. -/
theorem Modified.next (m : A.Modified O p) (ho : O ≤ z.smoothLocus) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ N),
      (letI := m.1; letI := IsProjective.isProper p
       (vanishingIdeal (p ≫ z).smoothLocus.compl).IsBlowup q) ∧ A.Modified O (q ≫ p) := by
  have := m.1
  have := IsProjective.isProper p
  let I := vanishingIdeal (p ≫ z).smoothLocus.compl
  exact ⟨_,I.π,I.isBlowup_π,m.blow_singular ho I.isBlowup_π⟩

#print axioms initial
#print axioms modify
#print axioms singular_stable
#print axioms Modified.next
end
end Positive.Whole.AtlasAction
