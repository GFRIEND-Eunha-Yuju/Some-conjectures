import TestCone55Models
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated

/-! Base change of the actual model and finite covers along the generic field point. -/
noncomputable section
namespace Q478.Generic59
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta.Geometry OAI.RelativeDenominators.EffectiveBase
open Q478.TheoremSeven.Cone55
set_option autoImplicit false

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)

/-- Any field point given by an injection hits the isomorphism locus of the model.
The projection is an isomorphism of schemes, not just bijective on points. -/
theorem model_iso {K : Type} [Field K] (σ : Γ(X.scheme, ⊤) →+* K)
    (hσ : Function.Injective σ) :
    IsIso (pullback.snd (Y.morphism ≫ X.scheme.toSpecΓ) (Sp.map σ)) := by
  have := Y.proper
  have hb := (birat_of_over Y.morphism (model_birational Y)).comp
    (Birat.of_isIso X.scheme.toSpecΓ)
  have := dominant_Sp σ hσ
  obtain ⟨t, ht⟩ := (Sp.map σ).denseRange.exists_mem_open (isoLocus _).isOpen
    hb.dense_isoLocus.nonempty
  apply isIso_of_range_subset_isoLocus (.of_hasPullback _ _)
  rintro _ ⟨x, rfl⟩
  rwa [Subsingleton.elim x t]

variable {Z : Scheme.{0}} (p : Z ⟶ Y.variety.scheme) [IsFinite p]

/-- The structure morphism of the base-changed cover is itself finite. -/
theorem finite_generic {K : Type} [Field K] (σ : Γ(X.scheme, ⊤) →+* K)
    (hσ : Function.Injective σ) :
    IsFinite (pullback.snd ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ) (Sp.map σ)) := by
  have := model_iso Y σ hσ
  rw [Category.assoc, ← pullbackRightPullbackFstIso_inv_snd_snd]
  infer_instance

/-- The literal pullback used for flat base change from global sections to their
fraction field. No integrality, flatness or surjectivity is required of the cover. -/
theorem affine_generic :
    IsAffine (pullback ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ)
      (Sp.map (algebraMap Γ(X.scheme, ⊤) (FractionRing Γ(X.scheme, ⊤))))) := by
  have := finite_generic Y p _ (IsFractionRing.injective Γ(X.scheme, ⊤)
    (FractionRing Γ(X.scheme, ⊤)))
  exact isAffine_of_isAffineHom (pullback.snd _ _)

#print axioms model_iso
#print axioms finite_generic
#print axioms affine_generic
end Q478.Generic59
